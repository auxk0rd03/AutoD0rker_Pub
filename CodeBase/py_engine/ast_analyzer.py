"""Deep structural AST verification for JavaScript, YAML, JSON, and HTML artifacts.

Collaborates with the Rust spider as Stage-2 syntactic verification using
esprima (JS AST), pyyaml (YAML tree), json, and lxml/BeautifulSoup4 (HTML DOM).
"""

from __future__ import annotations

import json
import math
import os
import sqlite3
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit

import esprima
import yaml
from bs4 import BeautifulSoup


PLACEHOLDER_MARKERS = (
    "your_api_key",
    "your-api-key",
    "changeme",
    "placeholder",
    "example",
    "dummy",
    "test_key",
    "redacted",
    "sample",
    "xxxx",
    "aaaa",
)


def calculate_shannon_entropy(text: str) -> float:
    """Computes Shannon information entropy H(X) in bits per character."""
    if not text:
        return 0.0
    freq: dict[str, int] = {}
    for ch in text:
        freq[ch] = freq.get(ch, 0) + 1
    length = len(text)
    return -sum((cnt / length) * math.log2(cnt / length) for cnt in freq.values())


def is_placeholder(val: str) -> bool:
    low = val.strip().lower()
    if len(low) < 6:
        return True
    return any(marker in low for marker in PLACEHOLDER_MARKERS)


def verify_html_dom_ast(html_text: str, check_kind: str) -> tuple[bool, str]:
    """Validates HTML DOM semantics without relying on raw substring scanning."""
    soup = BeautifulSoup(html_text, "lxml")
    title_el = soup.find("title")
    title_text = title_el.get_text(" ", strip=True) if title_el else ""

    if check_kind == "dir_index":
        has_title = "index of" in title_text.lower()
        anchors = soup.select("pre a[href], table a[href], ul li a[href]")
        has_listing = any(
            a.get("href", "") in ("../", "?C=N;O=D")
            or "parent directory" in a.get_text("", strip=True).lower()
            or "." in a.get("href", "")
            for a in anchors
        )
        return (has_title and has_listing), f"DOM_TITLE='{title_text}' anchors={len(anchors)}"

    if check_kind == "login_portal":
        has_pw = bool(soup.find("input", attrs={"type": "password"}))
        has_auth_form = any(
            any(
                tok in str(form.get(attr, "")).lower()
                for tok in ("login", "signin", "sign-in", "auth", "sso", "oauth", "saml")
            )
            for form in soup.find_all("form")
            for attr in ("action", "id", "name", "class")
        )
        return (has_pw or has_auth_form), f"password_input={has_pw} auth_form={has_auth_form}"

    return True, f"DOM_TITLE='{title_text}'"


def _walk_esprima_assignments(node: Any, out: list[tuple[str, str]]) -> None:
    """Recursively extracts (key, string_literal_value) from JS AST assignment/property nodes."""
    if node is None:
        return
    if isinstance(node, list):
        for item in node:
            _walk_esprima_assignments(item, out)
        return
    if not hasattr(node, "type"):
        return

    ntype = node.type
    if ntype == "VariableDeclarator":
        key_name = getattr(getattr(node, "id", None), "name", None)
        init = getattr(node, "init", None)
        if key_name and getattr(init, "type", None) == "Literal" and isinstance(init.value, str):
            out.append((str(key_name), init.value))
    elif ntype == "Property":
        key_node = getattr(node, "key", None)
        key_name = getattr(key_node, "name", None) or getattr(key_node, "value", None)
        val_node = getattr(node, "value", None)
        if key_name and getattr(val_node, "type", None) == "Literal" and isinstance(val_node.value, str):
            out.append((str(key_name), val_node.value))
    elif ntype == "AssignmentExpression":
        left = getattr(node, "left", None)
        right = getattr(node, "right", None)
        key_name = getattr(left, "name", None) or getattr(getattr(left, "property", None), "name", None)
        if key_name and getattr(right, "type", None) == "Literal" and isinstance(right.value, str):
            out.append((str(key_name), right.value))

    for attr_name in dir(node):
        if attr_name.startswith("_") or attr_name in ("type", "loc", "range"):
            continue
        child = getattr(node, attr_name, None)
        if isinstance(child, list) or hasattr(child, "type"):
            _walk_esprima_assignments(child, out)


def verify_js_ast_secret(js_source: str, target_keywords: tuple[str, ...] = ("aws", "secret", "key", "token", "password")) -> dict[str, Any]:
    """Parses JS with esprima (comment-aware) and checks structural secret assignments."""
    try:
        tree = esprima.parseScript(js_source, tolerant=True)
    except Exception:
        try:
            tree = esprima.parseModule(js_source, tolerant=True)
        except Exception as exc:
            return {"parsed": False, "error": str(exc), "verified_secrets": [], "suppressed_low_entropy": 0}

    assignments: list[tuple[str, str]] = []
    _walk_esprima_assignments(tree, assignments)

    verified_secrets: list[dict[str, Any]] = []
    suppressed_low_entropy = 0

    for key_name, val in assignments:
        key_low = key_name.lower()
        if any(kw in key_low for kw in target_keywords):
            ent = calculate_shannon_entropy(val)
            min_ent = 3.0 if val.startswith("AKIA") else 3.2
            if is_placeholder(val) or ent < min_ent:
                suppressed_low_entropy += 1
            else:
                redacted = f"{val[:4]}****{val[-4:]}" if len(val) > 8 else "****"
                verified_secrets.append(
                    {
                        "key": key_name,
                        "redacted": redacted,
                        "entropy_bps": round(ent * 100),
                    }
                )

    return {
        "parsed": True,
        "total_assignments": len(assignments),
        "verified_secrets": verified_secrets,
        "suppressed_low_entropy": suppressed_low_entropy,
    }


AUTH_ROUTE_MARKERS = (
    "/login",
    "/signin",
    "/sign-in",
    "/auth/",
    "/oauth",
    "/saml",
    "/sso",
    "/wp-login",
    "/bitrix/admin",
    "/admin/login",
)


def _walk_esprima_string_literals(node: Any, out: list[str]) -> None:
    """Recursively collects string literals and template chunks from an Esprima AST."""
    if node is None:
        return
    if isinstance(node, list):
        for item in node:
            _walk_esprima_string_literals(item, out)
        return
    if not hasattr(node, "type"):
        return

    ntype = node.type
    if ntype == "Literal" and isinstance(getattr(node, "value", None), str):
        out.append(node.value)
    elif ntype == "TemplateElement":
        cooked = getattr(getattr(node, "value", None), "cooked", None)
        if isinstance(cooked, str) and cooked:
            out.append(cooked)

    for attr_name in dir(node):
        if attr_name.startswith("_") or attr_name in ("type", "loc", "range"):
            continue
        child = getattr(node, attr_name, None)
        if isinstance(child, list) or hasattr(child, "type"):
            _walk_esprima_string_literals(child, out)


def verify_js_bundle_auth_surface(js_source: str) -> dict[str, Any]:
    """Verifies whether a harvested JS bundle exposes auth endpoint routes or real secret assignments."""
    try:
        tree = esprima.parseScript(js_source, tolerant=True)
    except Exception:
        try:
            tree = esprima.parseModule(js_source, tolerant=True)
        except Exception as exc:
            return {
                "parsed": False,
                "error": str(exc),
                "is_minified": False,
                "auth_routes": [],
                "verified_secrets": [],
                "has_auth_surface": False,
            }

    lines = js_source.splitlines() or [js_source]
    avg_line_len = len(js_source) / max(len(lines), 1)
    is_minified = len(js_source) > 300 and (avg_line_len > 160 or len(lines) <= 3)

    strings: list[str] = []
    _walk_esprima_string_literals(tree, strings)
    auth_routes = [
        s for s in strings
        if "/" in s and any(marker in s.lower() for marker in AUTH_ROUTE_MARKERS)
    ]

    secret_res = verify_js_ast_secret(js_source)
    verified_secrets = secret_res.get("verified_secrets", [])
    return {
        "parsed": True,
        "is_minified": is_minified,
        "auth_routes": auth_routes,
        "verified_secrets": verified_secrets,
        "has_auth_surface": bool(auth_routes or verified_secrets),
    }


def _resolve_harvested_js_candidates(
    endpoint: str,
    harvested_texts: dict[str, str],
    manifest: dict[str, str],
) -> list[str]:
    """Finds the harvested JS source matching an endpoint URL via manifest, filename, or JS pool."""
    mapped = manifest.get(endpoint.lower())
    if mapped and mapped in harvested_texts:
        return [harvested_texts[mapped]]

    ep_path = urlsplit(endpoint).path.lower()
    ep_base = ep_path.rsplit("/", 1)[-1] if "/" in ep_path else ep_path
    if ep_base:
        by_name = [
            txt
            for name, txt in harvested_texts.items()
            if name.lower().endswith((".js", ".mjs", ".cjs"))
            and ep_base in name.lower()
        ]
        if by_name:
            return by_name

    return [
        txt
        for name, txt in harvested_texts.items()
        if name.lower().endswith((".js", ".mjs", ".cjs"))
    ]


def recompute_surface_risk_score(conn: sqlite3.Connection, scan_id: int) -> int:
    """Recomputes scan_sessions.surface_risk_score identically to Rust db.rs after Stage-2 suppression."""
    rows = conn.execute(
        """
        SELECT severity, matched_endpoint, is_suppressed_fp
        FROM dork_findings
        WHERE scan_id = ?
        """,
        (scan_id,),
    ).fetchall()
    score = 0
    info_pts = 0
    unique_endpoints: set[str] = set()
    weights = {"CRITICAL": 30, "HIGH": 18, "MEDIUM": 10, "LOW": 4}
    for row in rows:
        if row["is_suppressed_fp"]:
            continue
        sev = str(row["severity"]).upper()
        if sev == "INFO":
            info_pts = min(info_pts + 1, 2)
            continue
        unique_endpoints.add(row["matched_endpoint"])
        score += weights.get(sev, 0)
    if score == 0 and info_pts == 0 and not unique_endpoints:
        return 0
    endpoint_bonus = min(len(unique_endpoints) * 3, 15)
    return max(0, min(100, score + info_pts + endpoint_bonus))


def verify_yaml_ast(yaml_text: str) -> tuple[bool, list[str]]:
    """Parses YAML syntax tree and checks valid structural configuration keys."""
    low = yaml_text.lstrip().lower()
    if low.startswith("<!doctype html") or low.startswith("<html"):
        return False, []
    try:
        loaded = yaml.safe_load(yaml_text)
    except yaml.YAMLError:
        return False, []
    if isinstance(loaded, dict):
        return True, [str(k) for k in loaded.keys()]
    if isinstance(loaded, list) and loaded:
        return True, [f"list[{len(loaded)}]"]
    return False, []


def verify_json_ast(json_text: str) -> tuple[bool, list[str]]:
    """Parses JSON document and checks valid object/array keys."""
    try:
        loaded = json.loads(json_text)
    except json.JSONDecodeError:
        return False, []
    if isinstance(loaded, dict):
        return True, [str(k) for k in loaded.keys()]
    if isinstance(loaded, list):
        return True, [f"array[{len(loaded)}]"]
    return False, []


def verify_scan_findings_in_db(db_path: str, scan_id: int, harvest_dir: str | None = None) -> dict[str, int]:
    """Performs Stage-2 Python AST confirmation on persisted findings for a scan.

    When harvest_dir is supplied, inspects harvested asset files using esprima/pyyaml/lxml.
    Any structural mismatch (e.g. non-YAML pretending to be YAML, or JS string literal without
    an assignment node) is flagged as suppressed FP inside an IMMEDIATE WAL transaction.
    """
    conn = sqlite3.connect(db_path, timeout=10.0)
    conn.execute("PRAGMA journal_mode = WAL;")
    conn.execute("PRAGMA foreign_keys = ON;")
    conn.row_factory = sqlite3.Row

    harvested_texts: dict[str, str] = {}
    harvest_manifest: dict[str, str] = {}
    if harvest_dir:
        hpath = Path(harvest_dir)
        if hpath.is_dir() and not hpath.is_symlink():
            for entry in sorted(hpath.iterdir()):
                if entry.is_file() and not entry.is_symlink():
                    try:
                        content = entry.read_text(encoding="utf-8", errors="replace")
                        if entry.name == "harvest_manifest.json":
                            parsed_manifest = json.loads(content)
                            if isinstance(parsed_manifest, dict):
                                harvest_manifest = {
                                    str(k).lower(): str(v)
                                    for k, v in parsed_manifest.items()
                                }
                        else:
                            harvested_texts[entry.name] = content
                    except (OSError, json.JSONDecodeError):
                        pass

    cur = conn.cursor()
    rows = cur.execute(
        """
        SELECT df.finding_id, df.ast_node_type, df.matched_endpoint, df.shannon_entropy_bps,
               df.is_suppressed_fp, dc.category, dc.dork_string
        FROM dork_findings df
        JOIN dork_catalog dc ON df.dork_id = dc.dork_id
        WHERE df.scan_id = ?
        """,
        (scan_id,),
    ).fetchall()

    confirmed = 0
    ast_rejected = 0

    conn.execute("BEGIN IMMEDIATE;")
    try:
        for row in rows:
            if row["is_suppressed_fp"]:
                continue
            node_type = row["ast_node_type"]
            endpoint = row["matched_endpoint"].lower()
            rejected = False

            # Match against harvested artifacts if available
            if node_type.startswith("YAML_") and harvested_texts:
                yaml_candidates = [
                    txt for name, txt in harvested_texts.items() if name.endswith((".yaml", ".yml"))
                ]
                if yaml_candidates and not any(verify_yaml_ast(t)[0] for t in yaml_candidates):
                    rejected = True

            if node_type.startswith("JSON_") and harvested_texts:
                json_candidates = [
                    txt for name, txt in harvested_texts.items() if name.endswith(".json")
                ]
                if json_candidates and not any(verify_json_ast(t)[0] for t in json_candidates):
                    rejected = True

            if node_type == "JS_SECRET_ASSIGN" and harvested_texts:
                js_candidates = _resolve_harvested_js_candidates(
                    row["matched_endpoint"], harvested_texts, harvest_manifest
                )
                if js_candidates:
                    any_verified = any(
                        bool(verify_js_ast_secret(t)["verified_secrets"]) for t in js_candidates
                    )
                    if not any_verified and "aws" in endpoint:
                        rejected = True

            # Stage-2 verification guard for chained/DOM login findings referencing JS bundles
            endpoint_path_low = urlsplit(endpoint).path.lower()
            category_low = str(row["category"]).lower()
            if (
                not rejected
                and harvested_texts
                and endpoint_path_low.endswith((".js", ".mjs", ".cjs"))
                and (
                    "login portal" in category_low
                    or node_type in ("DOM_LOGIN_FORM", "CHAIN_ROBOTS_SURFACE_PIVOT")
                )
            ):
                js_candidates = _resolve_harvested_js_candidates(
                    row["matched_endpoint"], harvested_texts, harvest_manifest
                )
                if js_candidates:
                    surfaces = [verify_js_bundle_auth_surface(t) for t in js_candidates]
                    if all(s["parsed"] and not s["has_auth_surface"] for s in surfaces):
                        rejected = True

            if rejected:
                ast_rejected += 1
                conn.execute(
                    "UPDATE dork_findings SET is_suppressed_fp = 1, severity = 'INFO' WHERE finding_id = ?",
                    (row["finding_id"],),
                )
            else:
                confirmed += 1

        if ast_rejected > 0:
            conn.execute(
                "UPDATE scan_telemetry SET ast_fp_dropped = ast_fp_dropped + ? WHERE scan_id = ?",
                (ast_rejected, scan_id),
            )
            updated_risk = recompute_surface_risk_score(conn, scan_id)
            conn.execute(
                "UPDATE scan_sessions SET surface_risk_score = ? WHERE scan_id = ?",
                (updated_risk, scan_id),
            )
        conn.commit()
    except Exception:
        conn.rollback()
        conn.close()
        raise

    conn.close()
    return {"confirmed": confirmed, "ast_rejected": ast_rejected}

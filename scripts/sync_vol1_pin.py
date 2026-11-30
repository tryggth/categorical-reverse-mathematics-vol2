#!/usr/bin/env python3
"""On-demand tool to bump `manifest.toml` `vol1_pinned_head`, refresh `build/vol1_pin/`, and audit Vol I contract drift."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any

from fence_check import (
    MANIFEST_PATH,
    PIN_MANIFEST_NAME,
    REPO_ROOT,
    cmd_verify,
    ensure_pin,
    load_manifest,
    resolve_pin_dir,
    resolve_pinned_commit,
    resolve_vol1_root,
)

VOL1_NODES_DIR = REPO_ROOT / "nodes" / "vol1"
DELTA_REPORT_PATH = REPO_ROOT / "logs" / "vol1_interface_delta.json"
DIFF_PATHS = ("docs", "HomotopyCRM", "references.bib")
LEAN_IDENT_RE = re.compile(r"HomotopyCRM\.[A-Za-z0-9_.]+")


def run_vol1_git(vol1_path: Path, args: list[str]) -> str:
    proc = subprocess.run(
        ["git", "-C", str(vol1_path), "--no-optional-locks", *args],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} in {vol1_path} failed ({proc.returncode}): {proc.stderr.strip()}"
        )
    return proc.stdout


def update_manifest_pinned_head(new_head: str) -> None:
    text = MANIFEST_PATH.read_text(encoding="utf-8")
    updated, count = re.subn(
        r'^(vol1_pinned_head\s*=\s*)"[^"]*"',
        f'\\1"{new_head}"',
        text,
        count=1,
        flags=re.MULTILINE,
    )
    if count != 1:
        raise RuntimeError("Could not uniquely locate vol1_pinned_head in manifest.toml")
    MANIFEST_PATH.write_text(updated, encoding="utf-8")


def parse_diff_summary(vol1_path: Path, old_commit: str, new_commit: str) -> list[dict[str, Any]]:
    status_out = run_vol1_git(
        vol1_path,
        ["diff", "--name-status", old_commit, new_commit, "--", *DIFF_PATHS],
    )
    numstat_out = run_vol1_git(
        vol1_path,
        ["diff", "--numstat", old_commit, new_commit, "--", *DIFF_PATHS],
    )
    stats_map: dict[str, tuple[str, str]] = {}
    for line in numstat_out.splitlines():
        parts = line.split("\t")
        if len(parts) >= 3:
            stats_map[parts[-1]] = (parts[0], parts[1])

    entries: list[dict[str, Any]] = []
    for line in status_out.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        status = parts[0]
        path = parts[-1]
        ins, dels = stats_map.get(path, ("", ""))
        rec: dict[str, Any] = {
            "status": status,
            "path": path,
            "insertions": ins,
            "deletions": dels,
        }
        if len(parts) == 3:
            rec["old_path"] = parts[1]
        entries.append(rec)
    return entries


def parse_tex_anchor(anchor: str) -> tuple[str, int | None]:
    if ":" in anchor:
        path_part, line_part = anchor.rsplit(":", 1)
        if line_part.isdigit():
            return path_part.strip(), int(line_part)
    return anchor.strip(), None


def audit_vol1_contracts(
    pin_dir: Path, changed_paths: set[str]
) -> tuple[list[dict[str, Any]], int]:
    lean_corpus = ""
    lean_root = pin_dir / "HomotopyCRM"
    if lean_root.exists():
        lean_corpus = "\n".join(
            p.read_text(encoding="utf-8", errors="replace")
            for p in sorted(lean_root.rglob("*.lean"))
            if not p.is_symlink()
        )

    audits: list[dict[str, Any]] = []
    drifted_count = 0
    for path in sorted(VOL1_NODES_DIR.glob("*.toml")):
        data = tomllib.loads(path.read_text(encoding="utf-8"))
        spec = data.get("spec", {})
        anchor = str(spec.get("vol1_tex_anchor", ""))
        label = str(spec.get("vol1_label", ""))
        lean_sym_raw = str(spec.get("vol1_lean_symbol", ""))
        rel_tex, expected_line = parse_tex_anchor(anchor)

        tex_path = pin_dir / rel_tex if rel_tex else None
        tex_exists = bool(tex_path and tex_path.is_file())
        label_lines: list[int] = []
        if tex_exists and label and tex_path is not None:
            needle = f"\\label{{{label}}}"
            for idx, ln in enumerate(tex_path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                if needle in ln:
                    label_lines.append(idx)

        referenced_lean_syms = sorted(set(LEAN_IDENT_RE.findall(lean_sym_raw)))
        missing_lean_syms: list[str] = []
        for sym in referenced_lean_syms:
            short = sym.split(".")[-1]
            if short not in lean_corpus:
                missing_lean_syms.append(sym)

        tex_changed = rel_tex in changed_paths
        line_drift = bool(expected_line is not None and label_lines and expected_line not in label_lines)
        missing_label = bool(label and not label_lines)
        drifted = (not tex_exists) or missing_label or line_drift or bool(missing_lean_syms) or tex_changed
        if drifted:
            drifted_count += 1

        audits.append(
            {
                "node_id": data["id"],
                "file_path": path.relative_to(REPO_ROOT).as_posix(),
                "vol1_tex_anchor": anchor,
                "vol1_label": label,
                "tex_exists": tex_exists,
                "tex_changed_in_diff": tex_changed,
                "expected_line": expected_line,
                "actual_label_lines": label_lines,
                "line_drift": line_drift,
                "missing_label": missing_label,
                "referenced_lean_symbols": referenced_lean_syms,
                "missing_lean_symbols": missing_lean_syms,
                "needs_review": drifted,
            }
        )
    return audits, drifted_count


def main() -> int:
    parser = argparse.ArgumentParser(
        description="On-demand tool to bump Volume I pin in manifest.toml and inspect contract drift."
    )
    parser.add_argument(
        "--to",
        required=True,
        help="Target Volume I commit SHA, branch, or tag to pin into manifest.toml and build/vol1_pin/.",
    )
    args = parser.parse_args()

    manifest = load_manifest()
    old_head = str(manifest["vol1_pinned_head"]).strip()
    vol1_display, vol1_path = resolve_vol1_root(manifest)
    pin_rel, pin_dir = resolve_pin_dir(manifest)

    pin_manifest_path = pin_dir / PIN_MANIFEST_NAME
    if pin_manifest_path.exists():
        old_commit = str(json.loads(pin_manifest_path.read_text(encoding="utf-8")).get("pinned_commit", ""))
    else:
        old_commit = resolve_pinned_commit(vol1_path, old_head)

    new_commit = resolve_pinned_commit(vol1_path, args.to)
    new_head = new_commit[:8]

    update_manifest_pinned_head(new_head)
    ensure_pin()
    if cmd_verify() != 0:
        sys.stderr.write("SYNC_VOL1_PIN_FAIL: fence verification failed after pin update.\n")
        return 1

    diff_entries = parse_diff_summary(vol1_path, old_commit, new_commit)
    changed_paths = {e["path"] for e in diff_entries}
    contract_audits, drifted_count = audit_vol1_contracts(pin_dir, changed_paths)

    delta_doc_rel = "docs/VOL1_INTERFACE_DELTA.md"
    delta_doc_path = pin_dir / delta_doc_rel
    delta_doc_info: dict[str, Any] = {
        "path": delta_doc_rel,
        "exists": delta_doc_path.is_file(),
        "changed_in_diff": delta_doc_rel in changed_paths,
        "sha256": hashlib.sha256(delta_doc_path.read_bytes()).hexdigest()
        if delta_doc_path.is_file()
        else None,
        "content": delta_doc_path.read_text(encoding="utf-8", errors="replace")
        if delta_doc_path.is_file()
        else None,
    }

    report = {
        "schema": "vol2.vol1_interface_delta.v1",
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "vol1_root_default": vol1_display,
        "vol1_pin_dir": pin_rel,
        "previous_pinned_head": old_head,
        "previous_pinned_commit": old_commit,
        "target_ref": args.to,
        "new_pinned_head": new_head,
        "new_pinned_commit": new_commit,
        "diff_paths_scope": list(DIFF_PATHS),
        "changed_files_count": len(diff_entries),
        "changed_files": diff_entries,
        "vol1_interface_delta_doc": delta_doc_info,
        "contracts_audited": len(contract_audits),
        "contracts_needing_review": drifted_count,
        "contracts": contract_audits,
    }
    DELTA_REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    DELTA_REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"SYNC_VOL1_PIN_OK from={old_head} to={new_head} "
        f"changed_files={len(diff_entries)} contracts_needing_review={drifted_count} "
        f"interface_delta_present={delta_doc_info['exists']} report={DELTA_REPORT_PATH.relative_to(REPO_ROOT)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Read-only Volume I snapshot pinning and fence verification (`build/vol1_pin/`)."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = REPO_ROOT / "manifest.toml"
FENCE_LOG_PATH = REPO_ROOT / "logs" / "vol1_fence.log"
PIN_ARCHIVE_PATHS = (
    "docs",
    "HomotopyCRM",
    "references.bib",
    "lake-manifest.json",
    "lean-toolchain",
)
PIN_MANIFEST_NAME = ".pin_manifest.json"


def load_manifest() -> dict[str, Any]:
    """Load `manifest.toml` from the repository root."""
    return tomllib.loads(MANIFEST_PATH.read_text(encoding="utf-8"))


def resolve_vol1_root(manifest: dict[str, Any] | None = None) -> tuple[str, Path]:
    """Resolve upstream Volume I path from `CRM_VOL1_ROOT` or `manifest.toml`."""
    cfg = manifest if manifest is not None else load_manifest()
    default_rel = str(cfg.get("vol1_root_default", "../categorical-reverse-mathematics"))
    raw = os.environ.get("CRM_VOL1_ROOT", default_rel)
    p = Path(raw)
    resolved = p.resolve() if p.is_absolute() else (REPO_ROOT / p).resolve()
    default_resolved = (REPO_ROOT / default_rel).resolve()
    display = default_rel if resolved == default_resolved else raw
    return display, resolved


def resolve_pin_dir(manifest: dict[str, Any] | None = None) -> tuple[str, Path]:
    """Resolve local immutable pin directory from `manifest.toml` `vol1_pin_dir`."""
    cfg = manifest if manifest is not None else load_manifest()
    raw = str(cfg.get("vol1_pin_dir", "build/vol1_pin"))
    p = Path(raw)
    resolved = p.resolve() if p.is_absolute() else (REPO_ROOT / p).resolve()
    try:
        display = resolved.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        display = raw
    return display, resolved


def resolve_pinned_commit(vol1_path: Path, ref: str) -> str:
    """Resolve a commit SHA from `<upstream>`'s git object store without taking git locks."""
    proc = subprocess.run(
        ["git", "-C", str(vol1_path), "--no-optional-locks", "rev-parse", f"{ref}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Failed to resolve Volume I ref '{ref}' in {vol1_path} ({proc.returncode}): {proc.stderr.strip()}"
        )
    return proc.stdout.strip()


def unlock_tree_writable(root: Path) -> None:
    """Restore user write bits (`0o755` dirs, `0o644` files) before refreshing a pin directory."""
    if not root.exists():
        return
    os.chmod(root, 0o755)
    for dirpath, dirnames, filenames in os.walk(root, topdown=True, followlinks=False):
        for dname in dirnames:
            dp = Path(dirpath) / dname
            if not dp.is_symlink():
                os.chmod(dp, 0o755)
        for fname in filenames:
            fp = Path(dirpath) / fname
            if not fp.is_symlink():
                os.chmod(fp, 0o644)


def lock_tree_readonly(root: Path) -> None:
    """Lock all files (`0o444`) and directories (`0o555`) read-only while keeping traversal."""
    for dirpath, dirnames, filenames in os.walk(root, topdown=False, followlinks=False):
        for fname in filenames:
            fp = Path(dirpath) / fname
            if not fp.is_symlink():
                os.chmod(fp, 0o444)
        for dname in dirnames:
            dp = Path(dirpath) / dname
            if not dp.is_symlink():
                os.chmod(dp, 0o555)
    os.chmod(root, 0o555)


def collect_pin_digests(pin_dir: Path) -> dict[str, str]:
    """Compute sorted `{rel_posix: sha256}` digests across `pin_dir`, rejecting symlinks."""
    digests: dict[str, str] = {}
    for dirpath, dirnames, filenames in os.walk(pin_dir, topdown=True, followlinks=False):
        for dname in dirnames:
            dp = Path(dirpath) / dname
            if dp.is_symlink():
                raise RuntimeError(f"Forbidden symlink inside pin directory: {dp}")
        for fname in filenames:
            fp = Path(dirpath) / fname
            if fp.is_symlink():
                raise RuntimeError(f"Forbidden symlink inside pin directory: {fp}")
            rel = fp.relative_to(pin_dir).as_posix()
            if rel == PIN_MANIFEST_NAME:
                continue
            digests[rel] = hashlib.sha256(fp.read_bytes()).hexdigest()
    return dict(sorted(digests.items()))


def check_readonly_tree(pin_dir: Path) -> tuple[list[str], int]:
    """Verify `(st_mode & 0o222) == 0` on `pin_dir` and every directory/file beneath it."""
    writable: list[str] = []
    checked = 0

    def _inspect(path: Path) -> None:
        nonlocal checked
        st = os.lstat(path)
        if stat.S_ISLNK(st.st_mode):
            writable.append(f"SYMLINK:{path.relative_to(pin_dir).as_posix()}")
            return
        checked += 1
        if (st.st_mode & 0o222) != 0:
            rel = "." if path == pin_dir else path.relative_to(pin_dir).as_posix()
            writable.append(f"{rel}(mode={oct(stat.S_IMODE(st.st_mode))})")

    _inspect(pin_dir)
    for dirpath, dirnames, filenames in os.walk(pin_dir, topdown=True, followlinks=False):
        for dname in dirnames:
            _inspect(Path(dirpath) / dname)
        for fname in filenames:
            _inspect(Path(dirpath) / fname)
    return writable, checked


def find_forbidden_vol1_symlinks(vol1_path: Path) -> list[str]:
    """Detect any symlink in Volume II (outside `.git`) targeting Volume I."""
    vol1_resolved = vol1_path.resolve()
    vol1_dirname = vol1_resolved.name
    hits: list[str] = []
    for dirpath, dirnames, filenames in os.walk(REPO_ROOT, topdown=True, followlinks=False):
        dirnames[:] = [d for d in dirnames if d != ".git"]
        for name in [*dirnames, *filenames]:
            p = Path(dirpath) / name
            if not p.is_symlink():
                continue
            raw_target = os.readlink(p)
            target_path = Path(raw_target)
            resolved = target_path.resolve() if target_path.is_absolute() else (p.parent / target_path).resolve()
            if (
                resolved == vol1_resolved
                or vol1_resolved in resolved.parents
                or vol1_dirname in target_path.parts
            ):
                hits.append(f"{p.relative_to(REPO_ROOT).as_posix()} -> {raw_target}")
    return sorted(hits)


def ensure_pin() -> dict[str, Any]:
    """Extract pinned Volume I tree into `build/vol1_pin/` via `git archive` and lock read-only."""
    manifest = load_manifest()
    pinned_head = str(manifest["vol1_pinned_head"]).strip()
    vol1_display, vol1_path = resolve_vol1_root(manifest)
    pin_rel, pin_dir = resolve_pin_dir(manifest)

    if not vol1_path.exists():
        raise RuntimeError(f"Upstream Volume I repository not found: {vol1_path}")

    pinned_commit = resolve_pinned_commit(vol1_path, pinned_head)
    if pin_dir.exists():
        unlock_tree_writable(pin_dir)
        shutil.rmtree(pin_dir)
    pin_dir.mkdir(parents=True, exist_ok=True)

    git_proc = subprocess.run(
        [
            "git",
            "-C",
            str(vol1_path),
            "--no-optional-locks",
            "archive",
            pinned_commit,
            "--",
            *PIN_ARCHIVE_PATHS,
        ],
        capture_output=True,
        check=False,
    )
    if git_proc.returncode != 0:
        raise RuntimeError(
            f"git archive failed for {pinned_commit} in {vol1_path} ({git_proc.returncode}): "
            f"{git_proc.stderr.decode('utf-8', errors='replace').strip()}"
        )

    tar_proc = subprocess.run(
        ["tar", "-x", "-C", str(pin_dir)],
        input=git_proc.stdout,
        capture_output=True,
        check=False,
    )
    if tar_proc.returncode != 0:
        raise RuntimeError(
            f"tar extract failed into {pin_dir} ({tar_proc.returncode}): "
            f"{tar_proc.stderr.decode('utf-8', errors='replace').strip()}"
        )

    files = collect_pin_digests(pin_dir)
    pin_manifest = {
        "schema": "vol2.vol1_pin_manifest.v1",
        "vol1_root_default": vol1_display,
        "pinned_head": pinned_head,
        "pinned_commit": pinned_commit,
        "archive_paths": list(PIN_ARCHIVE_PATHS),
        "created_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "files": files,
    }
    (pin_dir / PIN_MANIFEST_NAME).write_text(
        json.dumps(pin_manifest, indent=2) + "\n", encoding="utf-8"
    )
    lock_tree_readonly(pin_dir)
    print(
        f"FENCE_PIN_OK pinned_head={pinned_head} pinned_commit={pinned_commit} "
        f"pin_dir={pin_rel} files={len(files)}"
    )
    return pin_manifest


def cmd_verify() -> int:
    """Verify the local immutable `build/vol1_pin/` snapshot without reading upstream HEAD."""
    FENCE_LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    checked_at = dt.datetime.now(dt.timezone.utc).isoformat()
    manifest = load_manifest()
    expected_head = str(manifest["vol1_pinned_head"]).strip()
    vol1_display, vol1_path = resolve_vol1_root(manifest)
    pin_rel, pin_dir = resolve_pin_dir(manifest)
    pin_manifest_path = pin_dir / PIN_MANIFEST_NAME

    if (
        os.environ.get("GITHUB_ACTIONS") == "true"
        and not pin_manifest_path.exists()
        and not vol1_path.exists()
    ):
        log_text = (
            f"[{checked_at}] SKIPPED_REMOTE_CI vol1_root_default={vol1_display} "
            f"vol1_pin_dir={pin_rel}\n"
        )
        FENCE_LOG_PATH.write_text(log_text, encoding="utf-8")
        sys.stdout.write(log_text)
        return 0

    if not pin_manifest_path.exists():
        try:
            ensure_pin()
        except Exception as exc:
            msg = f"[{checked_at}] FENCE_VERIFY_FAIL auto_pin_error={exc}\n"
            FENCE_LOG_PATH.write_text(msg, encoding="utf-8")
            sys.stderr.write(msg)
            return 1

    try:
        pin_data = json.loads(pin_manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        msg = f"[{checked_at}] FENCE_VERIFY_FAIL invalid_pin_manifest={exc}\n"
        FENCE_LOG_PATH.write_text(msg, encoding="utf-8")
        sys.stderr.write(msg)
        return 1

    diffs: list[str] = []
    pinned_commit = str(pin_data.get("pinned_commit", ""))
    recorded_head = str(pin_data.get("pinned_head", ""))
    if recorded_head != expected_head:
        diffs.append(f"PINNED_HEAD_MISMATCH expected={expected_head} actual={recorded_head}")
    if not pinned_commit.startswith(expected_head):
        diffs.append(f"COMMIT_PREFIX_MISMATCH expected_prefix={expected_head} actual={pinned_commit}")

    expected_files = pin_data.get("files", {})
    if not isinstance(expected_files, dict) or not expected_files:
        diffs.append("EMPTY_OR_INVALID_PIN_FILES")
    else:
        try:
            actual_files = collect_pin_digests(pin_dir)
        except Exception as exc:
            diffs.append(f"PIN_WALK_ERROR:{exc}")
            actual_files = {}
        if actual_files != expected_files:
            exp_keys = set(expected_files.keys())
            act_keys = set(actual_files.keys())
            missing = sorted(exp_keys - act_keys)
            extra = sorted(act_keys - exp_keys)
            changed = sorted(k for k in (exp_keys & act_keys) if expected_files[k] != actual_files[k])
            diffs.append(
                f"DIGEST_MISMATCH missing={missing[:5]} extra={extra[:5]} changed={changed[:5]}"
            )

    writable_entries, readonly_checked = check_readonly_tree(pin_dir)
    if writable_entries:
        diffs.append(f"WRITABLE_OR_SYMLINK_IN_PIN entries={writable_entries[:5]}")

    bad_symlinks = find_forbidden_vol1_symlinks(vol1_path)
    if bad_symlinks:
        diffs.append(f"FORBIDDEN_VOL1_SYMLINKS links={bad_symlinks[:5]}")

    if diffs:
        log_text = (
            f"[{checked_at}] FENCE_VERIFY_FAIL pin_dir={pin_rel}\n"
            + "\n".join(diffs)
            + "\n"
        )
        FENCE_LOG_PATH.write_text(log_text, encoding="utf-8")
        sys.stderr.write(log_text)
        return 1

    log_text = (
        f"[{checked_at}] FENCE_VERIFY_OK pin_dir={pin_rel} pinned_head={expected_head} "
        f"pinned_commit={pinned_commit} files={len(expected_files)} readonly_checked={readonly_checked}\n"
    )
    FENCE_LOG_PATH.write_text(log_text, encoding="utf-8")
    sys.stdout.write(log_text)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Volume I immutable pin & fence checker.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--ensure-pin",
        action="store_true",
        help="Extract pinned Volume I git-archive snapshot into build/vol1_pin/ and lock read-only.",
    )
    group.add_argument(
        "--init",
        action="store_true",
        help="Alias for --ensure-pin.",
    )
    group.add_argument(
        "--verify",
        action="store_true",
        help="Verify build/vol1_pin/ matches manifest.toml vol1_pinned_head and is read-only.",
    )
    args = parser.parse_args()
    if args.ensure_pin or args.init:
        ensure_pin()
        return 0
    return cmd_verify()


if __name__ == "__main__":
    raise SystemExit(main())

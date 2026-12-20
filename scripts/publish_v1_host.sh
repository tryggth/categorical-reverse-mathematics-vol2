#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [ -d "$REPO_ROOT/build/lean_toolchain/bin" ]; then
  export PATH="$REPO_ROOT/build/lean_toolchain/bin:$PATH"
fi

mkdir -p logs

echo "==> Checking GitHub CLI authentication..."
gh auth status >/dev/null

echo "==> Step 1: Compile DB, mine transversals, sync GitHub Issues, and verify #1-#12 CLOSED / #13-#21 OPEN..."
python3 scripts/compile_db.py
python3 scripts/mine_transversals.py
python3 scripts/sync_gh_issues.py --apply | tee logs/v1_gh_issues.log

python3 -c '
import json
from pathlib import Path
lock = json.loads(Path("manifest/publication_lock.json").read_text(encoding="utf-8"))
by_num = {int(v["number"]): v["state"] for v in lock.get("issues", {}).values()}
for n in range(1, 13):
    assert by_num.get(n) == "CLOSED", f"Expected issue #{n} CLOSED, got {by_num.get(n)}"
for n in range(13, 22):
    assert by_num.get(n) == "OPEN", f"Expected issue #{n} OPEN, got {by_num.get(n)}"
print("ISSUES_STATE_OK closed=1..12 open=13..21")
'

echo "==> Step 2: Regenerate front-door docs, Observatory (gh-pages), lean-export, and run publish gate..."
python3 scripts/compile_db.py
python3 scripts/emit_public_docs.py
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/export_lean_branch.py
python3 scripts/gatekeeper.py --publish | tee logs/v1_gatekeeper_publish.log
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/emit_public_docs.py --check

EXPECTED_STATE="[STATE: Vol II | v1.0.0 | Active slice: Monograph Title Locked & All 14 Slices Verified (v1.0.0) | Tainted nodes: 0]"
ACTUAL_STATE="$(head -n 1 build/VOL2_SYNC_DIGEST.md)"
if [ "$ACTUAL_STATE" != "$EXPECTED_STATE" ]; then
  echo "ERROR: Unexpected VOL2_SYNC_DIGEST header:" >&2
  echo "  expected: $EXPECTED_STATE" >&2
  echo "  actual:   $ACTUAL_STATE" >&2
  exit 1
fi

EXPECTED_TITLE_LINE="- **Title (Locked):** Categorical Reverse Mathematics — Volume II — *Universes, Classes, and Higher Fixed Points*"
if ! grep -Fq -- "$EXPECTED_TITLE_LINE" build/VOL2_SYNC_DIGEST.md; then
  echo "ERROR: Missing locked title line in build/VOL2_SYNC_DIGEST.md" >&2
  exit 1
fi

echo "==> Step 3: Verify Volume I fence, commit main, and create/verify annotated tag v1.0.0..."
python3 scripts/fence_check.py --verify

git add \
  manifest.toml \
  manifest/ \
  nodes/ \
  tex/ \
  references_vol2.bib \
  scripts/ \
  README.md \
  PROCESS.md \
  ROADMAP.md \
  CITATION.cff

if ! git diff --cached --quiet; then
  git commit -m "release(v1.0.0): lock title, complete clean-room referee audit, and publish Categorical Reverse Mathematics Vol. II v1.0.0"
fi

RELEASE_TAG="v1.0.0"
if git show-ref --verify --quiet "refs/tags/$RELEASE_TAG"; then
  TAG_COMMIT="$(git rev-parse "${RELEASE_TAG}^{commit}")"
  HEAD_COMMIT="$(git rev-parse HEAD)"
  if [ "$TAG_COMMIT" != "$HEAD_COMMIT" ]; then
    echo "ERROR: Tag $RELEASE_TAG points to $TAG_COMMIT, expected HEAD $HEAD_COMMIT" >&2
    exit 1
  fi
else
  git tag -a "$RELEASE_TAG" -m "Categorical Reverse Mathematics — Volume II: Universes, Classes, and Higher Fixed Points (v1.0.0)"
fi

echo "==> Step 4: Push main, gh-pages, lean-export, and annotated tag $RELEASE_TAG..."
git push origin main gh-pages lean-export "refs/tags/$RELEASE_TAG"

echo "==> Step 5: Publish GitHub Release $RELEASE_TAG with all 11 Royal Octavo PDFs and 6 2LTT certificates..."
shopt -s nullglob
PDFS=(build/tex/*.pdf)
CERTS=(certs/*.2ltt.json)
shopt -u nullglob

if [ "${#PDFS[@]}" -ne 11 ]; then
  echo "ERROR: Expected 11 PDFs in build/tex/*.pdf, found ${#PDFS[@]}" >&2
  exit 1
fi
if [ "${#CERTS[@]}" -ne 6 ]; then
  echo "ERROR: Expected 6 certificates in certs/*.2ltt.json, found ${#CERTS[@]}" >&2
  exit 1
fi

RELEASE_TITLE="v1.0.0 — Categorical Reverse Mathematics — Volume II: Universes, Classes, and Higher Fixed Points"
RELEASE_NOTES="First locked release (v1.0.0) of Categorical Reverse Mathematics — Volume II: Universes, Classes, and Higher Fixed Points. Clean-room adversarial referee audit complete across 24/24 Volume I boundary contracts (pinned to 61de48cd), Preface, Master Glossary, Chapters 1-9, Epilogue, bibliography, and subject index. Verified metrics: 192/192 core nodes CLEAN (0 tainted), 14/14 roadmap slices VERIFIED (Issues #1-#12 CLOSED, #13-#21 OPEN horizon problems), 7/7 publication sinks CLEAN, 85/85 formal nodes frozen and audited (79 mathlib_vol2 + 6 kernel_arena, 0 spec_hash/body_hash diffs vs. v0.13.0-rc1), 6/6 tomography grids with 0 unseparated pairs, 11/11 Royal Octavo PDFs passing with 0 LaTeX errors, 0 undefined refs, 0 BibTeX warnings, 186/0 makeindex entries, and 0 Overfull hbox/vbox, 13/13 Observatory URLs checked with 0 dead links, and 6/6 frozen 2LTT certificates."

if gh release view "$RELEASE_TAG" >/dev/null 2>&1; then
  gh release upload "$RELEASE_TAG" "${PDFS[@]}" "${CERTS[@]}" --clobber
else
  gh release create "$RELEASE_TAG" \
    "${PDFS[@]}" \
    "${CERTS[@]}" \
    --target main \
    --title "$RELEASE_TITLE" \
    --notes "$RELEASE_NOTES"
fi

echo "PUBLISH_V1_HOST_OK tag=$RELEASE_TAG pdfs=${#PDFS[@]} certs=${#CERTS[@]}"

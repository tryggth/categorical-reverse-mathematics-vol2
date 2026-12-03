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

echo "==> Step 1: Sync GitHub labels, milestones, and issues (auto-close #12, open #18 & #19)..."
python3 scripts/compile_db.py
python3 scripts/sync_gh_issues.py --apply | tee logs/p12_gh_issues.log

echo "==> Step 2: Regenerate front-door docs, Observatory (gh-pages), lean-export, and run publish gate..."
python3 scripts/compile_db.py
python3 scripts/emit_public_docs.py
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/export_lean_branch.py
python3 scripts/gatekeeper.py --publish | tee logs/p12_gatekeeper_publish.log
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/emit_public_docs.py --check

EXPECTED_STATE="[STATE: Vol II | Phase 12 | Active slice: All 14 Slices Complete — Ch. 9 Closed (v0.12.0-ch09) | Tainted nodes: 0]"
ACTUAL_STATE="$(head -n 1 build/VOL2_SYNC_DIGEST.md)"
if [ "$ACTUAL_STATE" != "$EXPECTED_STATE" ]; then
  echo "ERROR: Unexpected VOL2_SYNC_DIGEST header:" >&2
  echo "  expected: $EXPECTED_STATE" >&2
  echo "  actual:   $ACTUAL_STATE" >&2
  exit 1
fi

echo "==> Step 3: Verify Volume I fence, commit main, push branches, and publish Release v0.12.0-ch09..."
python3 scripts/fence_check.py --verify

git add \
  manifest.toml \
  manifest/ \
  nodes/ \
  references_vol2.bib \
  scripts/ \
  README.md \
  PROCESS.md \
  ROADMAP.md \
  CITATION.cff

if ! git diff --cached --quiet; then
  git commit -m "feat(ch09): complete Chapter 9 CIC-vs-2LTT obstructions, proof tomography, and open horizons (14/14 slices verified)"
fi

git push origin main gh-pages lean-export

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

RELEASE_TAG="v0.12.0-ch09"
RELEASE_TITLE="v0.12.0-ch09 — Chapter 9 Complete: CIC-vs.-2LTT Obstructions, Proof Tomography, & Open Horizons (14/14 Slices Verified)"
RELEASE_NOTES="Phase 12 completion of Categorical Reverse Mathematics — Volume II (184/184 core nodes CLEAN, 14/14 roadmap slices VERIFIED, 83/83 formal nodes verified by AuditEnv + KernelArena, 0 unused structure projections across Ch. 9 §§9.4–9.5, 6/6 transversal grids separated, 11/11 Royal Octavo PDFs, and 6/6 frozen 2LTT certificates)."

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

echo "PUBLISH_P12_HOST_OK tag=$RELEASE_TAG pdfs=${#PDFS[@]} certs=${#CERTS[@]}"

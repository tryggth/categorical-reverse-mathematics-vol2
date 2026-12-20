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

echo "==> Step 1: Sync GitHub labels, milestones, and issues..."
python3 scripts/compile_db.py
python3 scripts/sync_gh_issues.py --apply | tee logs/p13a_gh_issues.log

echo "==> Step 2: Regenerate front-door docs, Observatory (gh-pages), lean-export, and run publish gate..."
python3 scripts/compile_db.py
python3 scripts/emit_public_docs.py
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/export_lean_branch.py
python3 scripts/gatekeeper.py --publish | tee logs/p13a_gatekeeper_publish.log
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/emit_public_docs.py --check

EXPECTED_STATE="[STATE: Vol II | Phase 13A | Active slice: ElTop_∞ & 2-CRM Proof-Cohomology Bridges + Zero-Overfull RC1 Complete (v0.13.0-rc1) | Tainted nodes: 0]"
ACTUAL_STATE="$(head -n 1 build/VOL2_SYNC_DIGEST.md)"
if [ "$ACTUAL_STATE" != "$EXPECTED_STATE" ]; then
  echo "ERROR: Unexpected VOL2_SYNC_DIGEST header:" >&2
  echo "  expected: $EXPECTED_STATE" >&2
  echo "  actual:   $ACTUAL_STATE" >&2
  exit 1
fi

echo "==> Step 3: Verify Volume I fence, commit main, push branches, and publish Release v0.13.0-rc1..."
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
  git commit -m "feat(rc1): integrate ElTop_infty universe-shift & 2-CRM proof-cohomology bridges, narrative cohesion, preface/glossary/index, and zero-overfull gate (v0.13.0-rc1)"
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

RELEASE_TAG="v0.13.0-rc1"
RELEASE_TITLE="v0.13.0-rc1 — Monograph Release Candidate 1: ElTop_∞ & 2-CRM Proof-Cohomology Bridges, Narrative Cohesion, Preface/Glossary/Index, & Zero-Overfull Royal Octavo Gate"
RELEASE_NOTES="Phase 13A release candidate of Categorical Reverse Mathematics — Volume II (192/192 core nodes CLEAN, 0 spec_hash diffs across all 184 prior nodes from v0.12.0-ch09, 0 body_hash diffs across all 83 pre-existing formal Lean/2LTT nodes, 85 audited formal nodes across 34 Lean modules including UniverseHierarchyShift.lean [164 lines, Emerald, 0 axioms] and ProofLevelCohomology.lean [250 lines, Emerald, 0 axioms], 14/14 roadmap slices VERIFIED, 9 open horizons [Issues #13-#21], Monograph Preface + Master Notation & Foundational Stratification Glossary, back-of-book Subject Index with 186 accepted / 0 rejected makeindex entries, 0 Overfull \\hbox/\\vbox across all 11/11 Royal Octavo PDFs, and 6/6 frozen 2LTT certificates)."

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

echo "PUBLISH_P13A_HOST_OK tag=$RELEASE_TAG pdfs=${#PDFS[@]} certs=${#CERTS[@]}"

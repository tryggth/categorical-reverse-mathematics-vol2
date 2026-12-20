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

echo "==> Step 1: Regenerate docs, Observatory + Yoneda AI Capsule (gh-pages), lean-export, and run publish gate..."
python3 scripts/compile_db.py
python3 scripts/mine_transversals.py
python3 scripts/emit_public_docs.py
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/export_lean_branch.py
python3 scripts/gatekeeper.py --publish | tee logs/v102_gatekeeper_publish.log
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/emit_public_docs.py --check
python3 scripts/emit_ai_capsule.py --check

EXPECTED_STATE="[STATE: Vol II | v1.0.2 | Active slice: Yoneda AI Capsule, Self-Hosted Badge, & AI Math Search Discovery Hooks (v1.0.2) | Tainted nodes: 0]"
ACTUAL_STATE="$(head -n 1 build/VOL2_SYNC_DIGEST.md)"
if [ "$ACTUAL_STATE" != "$EXPECTED_STATE" ]; then
  echo "ERROR: Unexpected VOL2_SYNC_DIGEST header:" >&2
  echo "  expected: $EXPECTED_STATE" >&2
  echo "  actual:   $ACTUAL_STATE" >&2
  exit 1
fi

EXPECTED_DOI_LINE="- **Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25460784"
if ! grep -Fq -- "$EXPECTED_DOI_LINE" build/VOL2_SYNC_DIGEST.md; then
  echo "ERROR: Missing Zenodo Concept DOI line in build/VOL2_SYNC_DIGEST.md" >&2
  exit 1
fi

EXPECTED_CAPSULE_LINE='- **Yoneda AI Capsule Freshness (`emit_ai_capsule.py --check`):** `PASS`'
if ! grep -Fq -- "$EXPECTED_CAPSULE_LINE" build/VOL2_SYNC_DIGEST.md; then
  echo "ERROR: Missing Yoneda AI Capsule PASS line in build/VOL2_SYNC_DIGEST.md" >&2
  exit 1
fi

echo "==> Step 2: Verify Volume I fence and commit main..."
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
  CITATION.cff \
  llms.txt

if ! git diff --cached --quiet; then
  git commit -m "feat(ai-capsule): add ~150-line Yoneda AI Capsule exporter (llms.txt, Croissant JSON-LD, 192 skeletons, 896 decls) and README badge (v1.0.2)"
fi

echo "==> Step 3: Create/verify annotated tag v1.0.2..."
RELEASE_TAG="v1.0.2"
if git show-ref --verify --quiet "refs/tags/$RELEASE_TAG"; then
  TAG_COMMIT="$(git rev-parse "${RELEASE_TAG}^{commit}")"
  HEAD_COMMIT="$(git rev-parse HEAD)"
  if [ "$TAG_COMMIT" != "$HEAD_COMMIT" ]; then
    echo "ERROR: Tag $RELEASE_TAG points to $TAG_COMMIT, expected HEAD $HEAD_COMMIT" >&2
    exit 1
  fi
else
  git tag -a "$RELEASE_TAG" -m "Categorical Reverse Mathematics — Volume II: Universes, Classes, and Higher Fixed Points (v1.0.2 — Yoneda AI Capsule & Discovery Hooks)"
fi

echo "==> Step 4: Push main, gh-pages, lean-export, and annotated tag $RELEASE_TAG..."
git push origin main gh-pages lean-export "refs/tags/$RELEASE_TAG"

echo "==> Step 5: Configure GitHub repository discovery topics..."
gh repo edit \
  --add-topic lean4,mathlib4,formal-mathematics,category-theory,topos-theory,homotopy-type-theory,two-level-type-theory,reverse-mathematics,llms-txt,croissant-ml

echo "==> Step 6: Publish GitHub Release $RELEASE_TAG with 11 PDFs, 6 2LTT certs, and Yoneda AI Capsule tarball (18 assets)..."
shopt -s nullglob
PDFS=(build/tex/*.pdf)
CERTS=(certs/*.2ltt.json)
shopt -u nullglob
CAPSULE_TAR="build/crm_vol2_yoneda_ai_capsule.tar.gz"

if [ "${#PDFS[@]}" -ne 11 ]; then
  echo "ERROR: Expected 11 PDFs in build/tex/*.pdf, found ${#PDFS[@]}" >&2
  exit 1
fi
if [ "${#CERTS[@]}" -ne 6 ]; then
  echo "ERROR: Expected 6 certificates in certs/*.2ltt.json, found ${#CERTS[@]}" >&2
  exit 1
fi
if [ ! -f "$CAPSULE_TAR" ]; then
  echo "ERROR: Missing AI Capsule tarball $CAPSULE_TAR" >&2
  exit 1
fi

TOTAL_ASSETS=$(( ${#PDFS[@]} + ${#CERTS[@]} + 1 ))
if [ "$TOTAL_ASSETS" -ne 18 ]; then
  echo "ERROR: Expected 18 release assets, found $TOTAL_ASSETS" >&2
  exit 1
fi

CONCEPT_DOI="10.5281/zenodo.25460784"
RELEASE_TITLE="v1.0.2 — Categorical Reverse Mathematics — Volume II (Yoneda AI Capsule & Discovery Hooks)"
RELEASE_NOTES="Point release v1.0.2 adding the deterministic Yoneda AI Capsule exporter (scripts/emit_ai_capsule.py), self-hosted shields-style badge (badges/ai_capsule.svg), llms.txt router, MLCommons Croissant 1.0 / Schema.org Dataset JSON-LD (ai/croissant.json), 192 prose-stripped formal skeletons (ai/claims.skeleton.jsonl), 896 Lean 4 / 2LTT declaration index rows (ai/declarations.lean4.jsonl), 6 Yoneda separation matrices (ai/touchstones.yoneda.jsonl), deterministic release archive crm_vol2_yoneda_ai_capsule.tar.gz, README.md discovery section and badge, and GitHub repository topics. Zero core churn: 192/192 core nodes frozen (0 spec_hash/body_hash/grounding_hash diffs vs. v1.0.1 d536507), 11/11 Royal Octavo PDFs passing (0 overfull, idx=186/0), 20/20 gh-pages URLs checked (0 dead), 6/6 frozen 2LTT certificates, archiving automatically on Zenodo under Concept DOI ${CONCEPT_DOI} (Vol. I Concept DOI 10.5281/zenodo.24238086)."

if gh release view "$RELEASE_TAG" >/dev/null 2>&1; then
  gh release upload "$RELEASE_TAG" "${PDFS[@]}" "${CERTS[@]}" "$CAPSULE_TAR" --clobber
else
  gh release create "$RELEASE_TAG" \
    "${PDFS[@]}" \
    "${CERTS[@]}" \
    "$CAPSULE_TAR" \
    --target main \
    --title "$RELEASE_TITLE" \
    --notes "$RELEASE_NOTES"
fi

echo "PUBLISH_V1_0_2_HOST_OK tag=${RELEASE_TAG} assets=${TOTAL_ASSETS} pdfs=${#PDFS[@]} certs=${#CERTS[@]} capsule=1 concept_doi=${CONCEPT_DOI}"

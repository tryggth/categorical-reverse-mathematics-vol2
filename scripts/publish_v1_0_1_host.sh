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

echo "==> Step 1: Regenerate docs, Observatory (gh-pages), lean-export, and run publish gate..."
python3 scripts/compile_db.py
python3 scripts/mine_transversals.py
python3 scripts/emit_public_docs.py
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/export_lean_branch.py
python3 scripts/gatekeeper.py --publish | tee logs/v101_gatekeeper_publish.log
python3 scripts/emit_observatory.py --commit-branch gh-pages
python3 scripts/emit_public_docs.py --check

EXPECTED_STATE="[STATE: Vol II | v1.0.1 | Active slice: Monograph Title Locked & Zenodo Concept DOI Stamped (v1.0.1) | Tainted nodes: 0]"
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
  CITATION.cff

if ! git diff --cached --quiet; then
  git commit -m "release(v1.0.1): stamp Zenodo Concept DOI across metadata, docs, observatory, and Royal Octavo PDFs"
fi

echo "==> Step 3: Create/verify annotated tag v1.0.1..."
RELEASE_TAG="v1.0.1"
if git show-ref --verify --quiet "refs/tags/$RELEASE_TAG"; then
  TAG_COMMIT="$(git rev-parse "${RELEASE_TAG}^{commit}")"
  HEAD_COMMIT="$(git rev-parse HEAD)"
  if [ "$TAG_COMMIT" != "$HEAD_COMMIT" ]; then
    echo "ERROR: Tag $RELEASE_TAG points to $TAG_COMMIT, expected HEAD $HEAD_COMMIT" >&2
    exit 1
  fi
else
  git tag -a "$RELEASE_TAG" -m "Categorical Reverse Mathematics — Volume II: Universes, Classes, and Higher Fixed Points (v1.0.1 — Zenodo Concept DOI 10.5281/zenodo.25460784)"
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

CONCEPT_DOI="10.5281/zenodo.25460784"
RELEASE_TITLE="v1.0.1 — Categorical Reverse Mathematics — Volume II (Zenodo Concept DOI ${CONCEPT_DOI})"
RELEASE_NOTES="Point release v1.0.1 stamping the minted Zenodo Concept DOI (${CONCEPT_DOI}, https://doi.org/${CONCEPT_DOI}; v1.0.0 version DOI 10.5281/zenodo.25460785) across manifest.toml, Zenodo-safe CITATION.cff (single SPDX license string, quoted version, identifiers block), README.md Hero badge and links, Glass-Box Observatory header, VOL2_SYNC_DIGEST.md, lean-export manifest, and Royal Octavo monograph/claims-ledger title and imprint pages alongside Volume I Concept DOI 10.5281/zenodo.24238086. Zero formal churn: 192/192 core nodes CLEAN (0 spec_hash diffs), 85/85 formal nodes frozen (0 body_hash diffs), 14/14 roadmap slices VERIFIED, 7/7 publication sinks CLEAN, 11/11 Royal Octavo PDFs passing with 0 overfull boxes and idx=186/0, 13/13 Observatory URLs checked with 0 dead links, and 6/6 frozen 2LTT certificates."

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

echo "PUBLISH_V1_0_1_HOST_OK tag=${RELEASE_TAG} pdfs=${#PDFS[@]} certs=${#CERTS[@]} concept_doi=${CONCEPT_DOI}"

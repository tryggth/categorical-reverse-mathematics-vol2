# Categorical Reverse Mathematics — Volume II
### *Universes, Classes, and Higher Fixed Points*

[![Glass-Box Observatory](https://tryggth.github.io/categorical-reverse-mathematics-vol2/badges/observatory.svg)](https://tryggth.github.io/categorical-reverse-mathematics-vol2/) [![Yoneda AI Capsule](https://tryggth.github.io/categorical-reverse-mathematics-vol2/badges/ai_capsule.svg)](https://tryggth.github.io/categorical-reverse-mathematics-vol2/llms.txt) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460784.svg)](https://doi.org/10.5281/zenodo.25460784)

> **[Live Interactive Glass-Box Observatory (GitHub Pages)](https://tryggth.github.io/categorical-reverse-mathematics-vol2/)** · **[How This Book Is Built (`PROCESS.md`)](PROCESS.md)** · **[14-Slice Project Plan (`ROADMAP.md`)](ROADMAP.md)**  
> **Live Royal Octavo PDFs:** [Monograph PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/crm_vol2_monograph.pdf) · [4-Part Master Claims Ledger PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/crm_vol2_claims_ledger.pdf) · [Ch. 1 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch01_probe_calibration.pdf) · [Ch. 2 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch02_class_set_kaleidoscope.pdf) · [Ch. 3 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch03_piset_transgression.pdf) · [Ch. 4 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch04_smallness_and_schemes.pdf) · [Ch. 5 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch05_borel_unraveling.pdf) · [Ch. 6 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch06_large_doctrines_vopenka.pdf) · [Ch. 7 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch07_inf_inf_calibration.pdf) · [Ch. 8 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch08_boffa_nu_anima.pdf) · [Ch. 9 Course Pack PDF](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch09_cic_vs_2ltt_horizons.pdf)  
> **Synced Engineering & Open-Problem Backlog:** [GitHub Issues](https://github.com/tryggth/categorical-reverse-mathematics-vol2/issues) · [Milestones](https://github.com/tryggth/categorical-reverse-mathematics-vol2/milestones)

> **Glass-Box 5-Fiber Formalization & Monograph Network (`Point Release v1.0.2 (Yoneda AI Capsule & Discovery Hooks)`)**  
> **Author:** James F. Walters (Port Townsend, Washington) · **License:** CC BY 4.0 · **Version:** `v1.0.2` · **Title Locked:** `true` · **Zenodo Concept DOI:** [`10.5281/zenodo.25460784`](https://doi.org/10.5281/zenodo.25460784)  
> **Companion to Volume I:** `../categorical-reverse-mathematics (HEAD 61de48cd)` · Zenodo Concept DOI [`10.5281/zenodo.24238086`](https://doi.org/10.5281/zenodo.24238086)

Volume II is developed as a **single-network, machine-checked mathematical and monograph architecture**. Every mathematical definition, theorem, counterexample, 2LTT certificate, LaTeX section, roadmap slice, and publication sink compiles into `build/vol2.duckdb` across five orthogonal fibers (`logical_dep`, `lean_dep`, `prose_paraphrase`, `notation`, `curriculum`) with zero cycles, disjoint 1-to-1 declaration ownership, and strict separation between **formal statement integrity (`spec_hash`)** and **proof/exposition edits (`body_hash`, `grounding_hash`)**.

## Book-Creation Architecture

```mermaid
flowchart LR
  SRC["nodes/**/*.toml + certs/*.2ltt.json"] --> DB["DuckDB (5 Acyclic Fibers + Two-Hash Taint Engine)"]
  DB --> TCB["mathlib_vol2 + KernelArena (Two-Package TCB)"]
  DB --> PDFS["11 Royal Octavo PDFs (Monograph, Ledger, Ch.1–Ch.9 Course Packs)"]
  TCB --> PDFS
  TCB --> SMAIN["pub:doc:* -> main (README, PROCESS, ROADMAP)"]
  PDFS --> SPAGES["pub:web/pdf:* -> gh-pages (Observatory + PDFs)"]
  SPAGES --> SMAIN
  TCB --> SLEAN["pub:branch:lean-export -> lean-export (Standalone Lean 4)"]
  DB --> SISS["pub:gh:issues-board -> GitHub Issues & Milestones"]
```

> **Branch Guide (Do Not Merge `lean-export` / `gh-pages` into `main`):**
> - **`main`** — Canonical single-network source of truth (`nodes/**/*.toml`, `certs/*.2ltt.json`, `scripts/`, `manifest/`, `README.md`, `PROCESS.md`, `ROADMAP.md`). All mathematical edits and PRs target `main` only.
> - **`lean-export`** — Standalone auto-generated Lean 4 + `KernelArena` projection branch (`scripts/export_lean_branch.py`, committed via `GIT_INDEX_FILE` without DuckDB or LaTeX). **Do not merge `lean-export` into `main`.**
> - **`gh-pages`** — Auto-generated static Glass-Box Observatory + 11 Royal Octavo PDFs (`scripts/emit_observatory.py`, committed via `GIT_INDEX_FILE`). **Do not merge `gh-pages` into `main`.**

## Live Public Surfaces

| Surface | Channel | Location |
|---|---|---|
| **Source Repository (`main`)** | GitHub | [tryggth/categorical-reverse-mathematics-vol2](https://github.com/tryggth/categorical-reverse-mathematics-vol2) |
| **Glass-Box Interactive Observatory** | `gh-pages` | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/](https://tryggth.github.io/categorical-reverse-mathematics-vol2/) |
| **Standalone Lean 4 + KernelArena Workspace** | `lean-export` | [branch `lean-export`](https://github.com/tryggth/categorical-reverse-mathematics-vol2/tree/lean-export) |
| **Zenodo Concept Archive (All Versions)** | Zenodo DOI | [10.5281/zenodo.25460784](https://doi.org/10.5281/zenodo.25460784) |
| **Royal Octavo Monograph PDF** | Observatory PDF | [crm_vol2_monograph.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/crm_vol2_monograph.pdf) |
| **4-Part Master Claims & Grounding Ledger PDF** | Observatory PDF | [crm_vol2_claims_ledger.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/crm_vol2_claims_ledger.pdf) |
| **Standalone Ch. 1 Course Pack PDF** | Observatory PDF | [course_pack_ch01_probe_calibration.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch01_probe_calibration.pdf) |
| **Standalone Ch. 2 Course Pack PDF** | Observatory PDF | [course_pack_ch02_class_set_kaleidoscope.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch02_class_set_kaleidoscope.pdf) |
| **Standalone Ch. 3 Course Pack PDF** | Observatory PDF | [course_pack_ch03_piset_transgression.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch03_piset_transgression.pdf) |
| **Standalone Ch. 4 Course Pack PDF** | Observatory PDF | [course_pack_ch04_smallness_and_schemes.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch04_smallness_and_schemes.pdf) |
| **Standalone Ch. 5 Course Pack PDF** | Observatory PDF | [course_pack_ch05_borel_unraveling.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch05_borel_unraveling.pdf) |
| **Standalone Ch. 6 Course Pack PDF** | Observatory PDF | [course_pack_ch06_large_doctrines_vopenka.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch06_large_doctrines_vopenka.pdf) |
| **Standalone Ch. 7 Course Pack PDF** | Observatory PDF | [course_pack_ch07_inf_inf_calibration.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch07_inf_inf_calibration.pdf) |
| **Standalone Ch. 8 Course Pack PDF** | Observatory PDF | [course_pack_ch08_boffa_nu_anima.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch08_boffa_nu_anima.pdf) |
| **Standalone Ch. 9 Course Pack PDF** | Observatory PDF | [course_pack_ch09_cic_vs_2ltt_horizons.pdf](https://tryggth.github.io/categorical-reverse-mathematics-vol2/pdfs/course_pack_ch09_cic_vs_2ltt_horizons.pdf) |
| **Glass-Box Methodology & Taint Engine Guide** | Repository Doc | [PROCESS.md](PROCESS.md) |
| **14-Slice Volume II Project Plan** | Repository Doc | [ROADMAP.md](ROADMAP.md) |

## AI & Formal Math Search Entrypoints (Yoneda Theory Capsule)

Deterministic **Forgetful Projection `F(X)`** stripping persuasive LaTeX prose transitions and tactic proofs down to exact formal specifications, disjoint Lean 4 / 2LTT declaration indices, and Yoneda separation matrices (zero wall-clock timestamps, zero local paths).

| Artifact | Format | Endpoint |
|---|---|---|
| **`llms.txt`** (also [`./llms.txt`](llms.txt) on `main`) | `llmstxt.org` Markdown router | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/llms.txt](https://tryggth.github.io/categorical-reverse-mathematics-vol2/llms.txt) |
| **`ai/CAPSULE_INDEX.json`** | Progressive-disclosure JSON router | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/CAPSULE_INDEX.json](https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/CAPSULE_INDEX.json) |
| **`ai/claims.skeleton.jsonl`** | 192 prose-stripped skeletons `F(X)` | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/claims.skeleton.jsonl](https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/claims.skeleton.jsonl) |
| **`ai/declarations.lean4.jsonl`** | 896 Lean 4 / 2LTT index rows | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/declarations.lean4.jsonl](https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/declarations.lean4.jsonl) |
| **`ai/touchstones.yoneda.jsonl`** | 6 separation matrices & prime transversals | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/touchstones.yoneda.jsonl](https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/touchstones.yoneda.jsonl) |
| **`ai/croissant.json`** | MLCommons Croissant 1.0 / Schema.org JSON-LD | [https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/croissant.json](https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/croissant.json) |
| **Branch `lean-export`** | Standalone Lean 4 + `KernelArena` workspace | [branch `lean-export`](https://github.com/tryggth/categorical-reverse-mathematics-vol2/tree/lean-export) |

```bash
curl -sL https://tryggth.github.io/categorical-reverse-mathematics-vol2/llms.txt | head -n 40
curl -sL https://tryggth.github.io/categorical-reverse-mathematics-vol2/ai/claims.skeleton.jsonl | jq -c 'select(.stratum=="sapphire") | {id,lean_module,spec_hash}'
git fetch origin lean-export && git checkout FETCH_HEAD -- mathlib_vol2 kernel_arena certs
```

## Current Verification Telemetry

- **Core Mathematical, Prose, & Symbol Nodes:** `192` (`192` CLEAN, `0` TAINTED across `1693` directed edges)
- **14-Slice Blueprint (`nodes/plan/*.toml`):** `14 VERIFIED`, `0 ACTIVE`, `0 PLANNED` — all 14 roadmap slices verified
- **Publication Sinks (`nodes/pub/*.toml`):** `7` sinks (`main_docs`, `gh_pages`, `lean_export`, `gh_issues`) with `0` edges into core/plan nodes (`pub_target -> pub_target` endpoint links allowed)
- **Two-Package TCB (`leanprover/lean4:v4.28.0`):** `890` disjoint Lean 4 declarations (`HomotopyCRMVol2` + `AuditEnv`) + `6` zero-`Mathlib` `KernelArena` 2LTT certificates (`0` `mathlib_vol2 -> kernel_arena` `lean_dep` edges)
- **Four-Color Stratum Spectrometer:** Emerald=92, Sapphire=3, Amber=8, Crimson=6, Prose/Symbol=83
- **Four-Part Grounding Cohorts:** Cohort I=75, Cohort II=63, Cohort III=30, Cohort IV=24

## Headline Verified Nodes (Locked via `prose_paraphrase`)

| Node ID | Title | Stratum | Blueprint Tier | Spec8 |
|---|---|---|---|---|
| `ch01:thm:mode3-orbit-stabilizer-exactness` | Mode (iii) Orbit-Stabilizer Exactness and (R_{2,2}, phi_aug) Decomposition | Amber (`propext` / `Quot.sound`) | `lean_ok` | `8dbdf070` |
| `ch01:rem:trident-mode3-2ltt-bootstrap` | Mode (iii) Obstruction Trident Preview: Zero-Mathlib 2LTT Bootstrap | Emerald (Axiom-Free) | `twoltt_ok` | `789da10e` |
| `ch01:def:probe-suite` | Doctrinal Problem and Calibrated Probe Suite (Clauses 1–3) | Emerald (Axiom-Free) | `lean_witness` | `069b4c14` |
| `ch01:thm:scotoma-pareto-trichotomy` | Epistemic Trichotomy: Scotoma, Unique Residuum, or Pareto Schism | Crimson (`Classical.choice`) | `lean_ok` | `73d0580b` |
| `ch01:thm:flow-f1-threshold-order` | Flow F1 Threshold Ordering (t_wake <= t_dogma) | Emerald (Axiom-Free) | `lean_ok` | `d8f9b2fd` |
| `ch01:cex:flow-f1-frontier-nonmonotone` | Finite 5-Point Counterexample: Non-Monotone Pareto Cardinality (1 -> 2 -> 1) | Emerald (Axiom-Free) | `lean_ok` | `08bfdee1` |
| `ch01:prop:extent-transversal-galois` | 2-Chu Extent-Transversal Galois Duality and Maximal-vs.-Minimal Reconciliation | Emerald (Axiom-Free) | `lean_ok` | `8e07cdaa` |
| `ch01:thm:flow-f2-four-rung-escalation` | Flow F2 Strict Four-Rung Stability Escalation and Etale Slice Collapse | Emerald (Axiom-Free) | `lean_witness` | `ad78ce8e` |
| `ch01:prop:flow-f3-lt-partition-and-schism` | Flow F3 Reflective Localization Partition (3^k 2^m) and Realizability Pareto Schism | Emerald (Axiom-Free) | `lean_witness` | `20719a85` |
| `ch01:thm:flow-f4-split-polarity-transport` | Flow F4 Split-Polarity Transport Law Along Mixed-Variance Conversions | Emerald (Axiom-Free) | `lean_ok` | `8127e3cb` |
| `ch01:prop:topological-no-schism` | Topological No-Schism Principle Under Binary Union Closure | Emerald (Axiom-Free) | `lean_ok` | `05485242` |
| `ch01:thm:zero-giraud-representation` | Constructive 0-Giraud Representation Theorem and Banishment of Dogma and Immortal Casuistry | Emerald (Axiom-Free) | `lean_ok` | `af254dbf` |
| `ch01:thm:zero-giraud-living-zone-zorn` | 0-Giraud Living-Zone Existence Theorem via Zorn's Lemma | Crimson (`Classical.choice`) | `lean_ok` | `8bfdda6e` |
| `ch01:cex:p0-independent-of-p1-p5` | Independence of Core-Target Aperture (P0) from 0-Giraud Axioms (P1)-(P5) | Emerald (Axiom-Free) | `lean_ok` | `50684198` |
| `ch01:def:operational-currencies` | The Four CRM Operational Currency Regimes | Emerald (Axiom-Free) | `lean_ok` | `a127c150` |
| `ch01:thm:morita-resource-interleaving` | Quasi-Isometric Morita Resource Interleaving Theorem | Emerald (Axiom-Free) | `lean_witness` | `b120a3e9` |
| `ch01:cex:russells-socks-levelwise-morita-failure` | Russell's Socks Touchstone: Failure of Levelwise Morita Invariance at k = 1 | Emerald (Axiom-Free) | `lean_ok` | `c177cab6` |
| `ch02:thm:three-way-pullback-failure` | Three-Way Failure of Naive Model-Space Pullback Along pi_Set | Emerald (Axiom-Free) | `lean_ok` | `afa92d11` |
| `ch02:thm:def-left-adjoint-coreflection` | Minimal Definability Adjunction Def -| pi_Set and Coreflective Fiber Initiality | Emerald (Axiom-Free) | `lean_ok` | `57ef4252` |
| `ch02:thm:williams-fixed-set-kaleidoscope` | Williams's Fixed-Set Universality Theorem and Independent-Generator Fiber Embedding | Emerald (Axiom-Free) | `lean_witness` | `a3c7fbe2` |
| `ch03:thm:anafunctor-vs-functorial-gc-splitting` | Choiceless Saturated Anafunctoriality vs. Functorial Global Choice Splitting | Emerald (Axiom-Free) | `lean_ok` | `a455dc71` |
| `ch03:thm:piset-transgression-exactness` | Lindenbaum-Stone Transgression Operator d_Set and Syntactic Pullback Exactness | Emerald (Axiom-Free) | `lean_ok` | `f3f02470` |
| `ch03:thm:two-valve-transgression-dichotomy` | Two-Valve Base-Fiber Transgression Dichotomy Across (Replacement x Foundation) | Emerald (Axiom-Free) | `lean_witness` | `081b56a7` |
| `ch04:thm:replacement-iff-covariant-powerset` | Axiom VI Replacement Equivalence with Covariant Powerclasses and Family Unions | Emerald (Axiom-Free) | `lean_ok` | `8f64a9af` |
| `ch04:thm:pointillist-continuum-and-czf-split` | Pointillist Continuum in H(aleph_1) and Constructive CZF Omega^X / 2^X Split | Emerald (Axiom-Free) | `lean_ok` | `caa1ceee` |
| `ch04:thm:prime-spectrum-krull-choice-gate` | Krull Prime-Spectrum Inhabitation Crosses the Crimson Choice Gate | Crimson (`Classical.choice`) | `lean_ok` | `c19cda53` |
| `ch04:thm:waterhouse-fpqc-smallness-escape` | Waterhouse's fpqc Smallness Escape and Clausen-Scholze Cutoff | Emerald (Axiom-Free) | `lean_witness` | `3ab58d38` |
| `ch05:thm:covering-clopen-strategy-transfer` | Unraveling Coverings, Strategy Reflection, and Constructive Clopen Determinacy | Emerald (Axiom-Free) | `lean_ok` | `b8f94ce1` |
| `ch05:thm:borel-unraveling-residuum-dichotomy` | Class-Coalgebra Unraveling Reflection and the Sharp ZFC^- vs. ZC Pincer (Resolving Volume I Problem 15) | Emerald (Axiom-Free) | `lean_ok` | `6d1641b8` |
| `ch05:thm:potentialist-cut-isolation-and-overspill` | Modal S4 Cut-Isolation and Constructive Standard/Nonstandard Overspill | Emerald (Axiom-Free) | `lean_ok` | `a8b23773` |
| `ch06:thm:pseudo-exact-completion-coshep-reversal` | Stratum I Smallness Conservation and Constructive COSHEP Saturation Reversal | Emerald (Axiom-Free) | `lean_ok` | `f797961d` |
| `ch06:thm:adamek-chain-initial-algebra-calibration` | Adamek Chain Initial Algebra Stabilization and Bounded (GBC) vs. Ord-Length (ETR_Ord) Recursion | Emerald (Axiom-Free) | `lean_ok` | `5afbef8e` |
| `ch06:thm:large-kan-impredicative-comprehension-barrier` | Pointwise {0,1}-Enriched Large Kan Extensions Bi-Definable with Impredicative Pi^1_1 Comprehension | Emerald (Axiom-Free) | `lean_ok` | `3e1b4118` |
| `ch06:thm:orthogonality-reflector-vopenka-equivalence` | Small-Orthogonality Reflectivity, Rigid Proper Classes (Vopenka Core), and Clause (3) Safety | Emerald (Axiom-Free) | `lean_ok` | `d0d3be52` |
| `ch07:thm:cat-le-omega-gbc-zero-step-sufficiency` | Single-Pass Finite-Depth Stabilization of Cat_{<= omega} Inside GBC Without Ord-Length Recursion | Emerald (Axiom-Free) | `lean_ok` | `9af612e5` |
| `ch07:thm:coinductive-invertibility-dc-and-gc-split` | Guardrail 4 Coinductive Choice Splitting: DC-Stream Unfolding (ICaTT Tier 3) vs. NBG's Global Choice | Emerald (Axiom-Free) | `lean_ok` | `d7372c84` |
| `ch07:thm:enr-iteration-etr-ord-vs-km-threshold` | Metatheoretic Thresholds of Enr-Iteration: ETR_Ord vs. Non-Set-Like ETR and Impredicative KM | Emerald (Axiom-Free) | `lean_ok` | `6fac321f` |
| `ch07:thm:directed-loop-truncation-dichotomy` | Directed Loop-Truncation Commutation in Positive Degrees vs. pi_0 Grothendieck Collapse Wall | Emerald (Axiom-Free) | `lean_ok` | `8738b791` |
| `ch08:thm:wellfounded-initial-vs-terminal-bisimulation` | Well-Founded Initial vs. Terminal Bisimulation, Quine/Boffa Escape, and Reachable Smallness | Emerald (Axiom-Free) | `lean_ok` | `db4570e5` |
| `ch08:thm:gylterud-hereditary-minus1-vs-multiset-multiplicity` | Gylterud Outer 0-Truncation Multiplicity vs. Hereditary (-1)-Truncation Set Rigidity | Emerald (Axiom-Free) | `lean_ok` | `932eec4e` |
| `ch08:prop:apg-bisimulation-quotient-afa-gate` | Aczel AFA Quotient Gate via Bisimulation Without Classical.choice (Amber) | Amber (`propext` / `Quot.sound`) | `lean_ok` | `52d986cf` |
| `ch08:thm:rieger-bernays-slice-twin-vs-global-scotoma` | Guardrail 1 Refutation of IAC, Pointless Slice Twin Z/2Z-Torsor, and Global T_odd Parity Torsor in Cont(Sym(Q_0)) | Emerald (Axiom-Free) | `lean_ok` | `eeee58e0` |
| `ch08:prop:guardrail1-discrete-a5-iac-separation` | Guardrail 1 Positive Witness: Discrete A_5 Topos Validates IAC, Refutes AC, and Kills Z/2Z Cocycles | Emerald (Axiom-Free) | `lean_ok` | `26c67207` |
| `ch08:thm:nu-anima-rieger-bernays-decalage` | Finite-Unrolling Loop Hierarchy and Equivariant Decalage from nu P_Anima to Cont(Sym(Q_0)) | Emerald (Axiom-Free) | `lean_ok` | `b4e0edfb` |
| `ch08:prop:perfect-kernel-abelianization-scotoma` | Perfect-Kernel Abelianization Scotoma and Non-Abelian A_5 Obstruction Probe | Emerald (Axiom-Free) | `lean_ok` | `c91bb86b` |
| `ch09:prop:pure-kan-path-symmetry-cert` | Pure Kan Path Symmetry on Fibrant Booleans (KernelArena Rung 1) | Emerald (Axiom-Free) | `twoltt_ok` | `5c019cc2` |
| `ch09:thm:bool-univalence-holonomy-cert` | Boolean Univalence Holonomy via Regularity-Safe V-Types (Sapphire Certificate) | Sapphire (Safe 2LTT) | `twoltt_ok` | `da782c71` |
| `ch09:thm:nu-anima-quine-double-loop-cert` | Quine Double-Loop Z/2Z Univalence Holonomy and Internal Non-Triviality (Sapphire Certificate) | Sapphire (Safe 2LTT) | `twoltt_ok` | `81954138` |
| `ch09:thm:cofib-solver-presheaf-soundness` | Presheaf Soundness of KernelArena's Partition-Refinement Cofibration Solver | Emerald (Axiom-Free) | `lean_ok` | `23ca8e25` |
| `ch09:thm:cset-nu-anima-loop-zmod2` | Predicative nu P_Anima Container Presheaf in cSet and Exact Loop Group Isomorphism Omega(nu P_Anima, [q, q]) = Z/2Z | Amber (`propext` / `Quot.sound`) | `lean_ok` | `b820673e` |
| `ch09:thm:verified-cert-suite-presheaf-bridge` | End-to-End Presheaf Soundness Bridge for the Verified KernelArena Certificate Suite | Amber (`propext` / `Quot.sound`) | `lean_ok` | `1ba7ed71` |
| `ch09:thm:uip-blocks-bool-univalence` | Obstruction I: Global UIP Blocks Non-Trivial Bool Univalence and Collapses U^f_l into U^s_l | Emerald (Axiom-Free) | `lean_ok` | `38fd030f` |
| `ch09:thm:pi0-pullback-delooping-defect` | Obstruction IIa: pi_0 Homotopy Pullback Defect Over B(Z/2Z) (Amber, Zero Choice) | Amber (`propext` / `Quot.sound`) | `lean_ok` | `df356cb3` |
| `ch09:thm:el-skeleton-descent-iff-global-choice` | Obstruction IIb: Universe Skeleton Descent ElSkel Iff Uniform Global Choice (Crimson) | Crimson (`Classical.choice`) | `lean_ok` | `c11d1a57` |
| `ch09:prop:universe-hierarchy-shift-noninjectivity` | Cumulative Universe Hierarchy Shift Non-Injectivity and Finite-k Boundary | Emerald (Axiom-Free) | `lean_ok` | `41fa89b5` |
| `ch09:thm:nonminimal-transversal-compression-and-scotoma` | Strict Weight Compression of Non-Minimal Transversals and Single-Probe Deletion Scotoma | Emerald (Axiom-Free) | `lean_ok` | `11a2f652` |
| `ch09:thm:two-crm-nonprincipal-cocycle-and-baer-synthesis` | 2-CRM Non-Principality Z/2Z Cocycle, Four-Point Poset Circle Collapse, and Quotient-Free Baer Synthesis | Emerald (Axiom-Free) | `lean_ok` | `f94256fc` |

## Quickstart & Local Verification

```bash
# 1. Compile the 5-fiber DuckDB network and run structural/honesty gates
python3 scripts/compile_db.py

# 2. Verify generated front-door documentation freshness
python3 scripts/emit_public_docs.py --check

# 3. Emit Lean 4 sources and run zero-Mathlib 2LTT KernelArena self-tests + cert checks
python3 scripts/emit_lean.py
lake --dir kernel_arena build
lake --dir kernel_arena exe kernel-arena --self-test
lake --dir kernel_arena exe kernel-arena verify certs/ch01_bool_id_bootstrap.2ltt.json
lake --dir kernel_arena exe kernel-arena verify certs/tcb_r1_path_sym_kan.2ltt.json
lake --dir kernel_arena exe kernel-arena verify certs/tcb_r1_univ_bool_ua_not_holonomy.2ltt.json
lake --dir kernel_arena exe kernel-arena verify certs/tcb_r2_wanima_elim_compute.2ltt.json
lake --dir kernel_arena exe kernel-arena verify certs/tcb_r2_nu_boffa_twocycle_bisim_quine.2ltt.json
lake --dir kernel_arena exe kernel-arena verify certs/quine_double_loop_zmod2.2ltt.json

# 4. Build Mathlib Vol II modules and run AuditEnv axiom/stratum/hidden-edge checks
(cd mathlib_vol2 && lake exe cache get && lake build HomotopyCRM audit_env && lake exe audit_env ../build/audit_nodes_manifest.json)

# 5. Run the complete verification gatekeeper (including Royal Octavo PDFs locally)
python3 scripts/gatekeeper.py
```

> **Note on Standalone Lean Use:** If you only want the generated Lean 4 + `KernelArena` codebase without compiling DuckDB or LaTeX, switch to or clone the standalone [`lean-export`](https://github.com/tryggth/categorical-reverse-mathematics-vol2/tree/lean-export) branch.

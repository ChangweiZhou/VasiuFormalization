# Vasiu Source Coverage and Work Estimate

Date: 2026-09-20
Repository: `VasiuProject-archon-pilot`, branch `archon-pilot`, checkpoint `b8ef6aa`
Source of record: `Va3_src/Va3_2003.tex` (Vasiu, *Integral Canonical Models of
Shimura Varieties of Preabelian Type*, arXiv `math/0307098`; published Asian J.
Math. **3** (1999) 401–518)
Donor assessed: `~/Downloads/fermats-last-theorem-main.zip`

## 1. Purpose

Two questions, answered by measurement rather than inspection of prose:

1. Which theorems and lemmas of the source paper are represented in the Lean
   repository, and which of those representations are faithful?
2. Given what is already available in the Fermat's Last Theorem donor corpus,
   how much work remains?

Companion documents: `VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md` (findings and
corrections), `VASIU_SOURCE_REQUIREMENTS_VS_IMPLEMENTATION_DRIFT_2026-09-20.md`
(source-trace review), `VASIU_UNITED_HOSTILE_AUDIT_2026-09-20.md` (first pass).

## 2. Method

- Every `\Proclaim{...}` block extracted from the source: **328 blocks**,
  **271 numbered**, 57 unnumbered (headline `Theorem 0/1/1.1/2*/3*` plus
  proof-internal Steps, Cases, Claims, Sublemmas).
- Every `[Va3, ...]` citation extracted from the 1071 Lean modules
  (**846 citation sites**) and its section numbers normalised.
- For results with no citation, a **concept search** over all 1071 modules for
  the distinctive vocabulary of the statement — because a result can be
  formalized without citing its number.
- The donor corpus was extracted (**60,474 `.lean` files**) and searched at
  declaration and docstring level, not by filename.

No Lean build was required for any number in this report.

## 3. Citation coverage of the source

| | |
|---|---|
| Numbered items | **271** |
| Cited anywhere in Lean | **33 (12%)** |
| Never cited | **238 (88%)** |
| Distinct source sections appearing in citations | **32** |
| Uncited items whose title names a result type | **54** |
| Headline theorems (0, 1, 1.1, 2\*, 3\*) cited | **0** |

Citations are extremely concentrated: **473 of 846 (56%) cite `3.2.3` alone**,
the integral-canonical-model definition. The next four are `6.1.2*` (77),
`3.2.3.3` (87 sites), `§2.1` (56) and `6.2.3` (50).

**Nothing from Chapter 4 and nothing from Chapter 5 is cited anywhere.** From
Chapter 6 only `6.1`, `6.1.2*`, `6.2`, `6.2.3`.

## 4. The representation-without-citation check

Concept searches over `RequestProject/`. `B` = represented as a named external
boundary (not proved); `P` = adjacent material only; `NR` = no trace.

Result over the 54 uncited named results: **NR 43, P 8, B 3.**

Three are genuinely represented without citing their number — `2.3`
(Shimura pair, via `ShimuraDatumBoundary` / `ActualShimuraDatum`), `5.8.1`
(good embedding) and `5.8.3` (good lattice), the last two as abstract `Prop`
fields of `GoodEmbeddingBoundary`, with `IsGoodLatticeWithRespectTo` combining
one real condition (perfect form) with the external half.

### The structural gap

> **The extended extension property (EEP) does not exist in the repository.**
> `grep -rl "EEP" RequestProject/` returns **0 files**.

Va3 defines EEP at 3.2.3(4). Six uncited results are *about* EEP — `3.5.1`,
`5.6.2`, `6.2.2`, `6.2.4`, `6.3.1`, `6.4.2.2` — and none can be represented
while it is absent. `SEP` appears in 2 files, `WEP` in 1, both only inside the
`3.2.3.3` base-change material.

Also absent entirely (0 files each): `p-healthy` (3.2.2.3.1), `strongly smooth`
and `quasi-strongly smooth` (3.4.8, 6.2.4.1, 6.4.2.1), `special quadruple`
(3.2.10, 3.2.11), `very good embedding` (5.8.6, 5.8.7), `formal immersion`
(5.6.1).

## 5. Per-item verdicts — all 54 uncited named results

| Va3 | Title | Verdict | Evidence |
|---|---|---|---|
| 2.3 | Definition of a (complex) Shimura variety | **B** | Shimura pair/datum: `ShimuraDatumBoundary`, `ActualShimuraDatum` (boundary structure) |
| 2.10 | Definition of special points | **P** | `specialPoint` 20 files |
| 3.1.2.1 | Proposition | **NR** | no trace |
| 3.1.3 | Lemma | **NR** | no trace |
| 3.1.3.1 | Claim | **NR** | no trace |
| 3.1.6 | Lemma | **NR** | no trace |
| 3.2.2.2 | Lemma | **NR** | no trace |
| 3.2.2.3.1 | Definition | **NR** | `p-healthy` 0 files |
| 3.2.10 | Definition | **NR** | `specialQuadruple` 0 files |
| 3.2.11 | Lemma | **NR** | `specialQuadruple` 0 files |
| 3.3.2 | Lemma | **NR** | no trace |
| 3.3.3 | Corollary | **NR** | no trace |
| 3.4.7 | Corollary | **NR** | no trace |
| 3.4.8 | Definition | **NR** | `stronglySmooth` 0 files |
| 3.5.1 | Definition | **NR** | `EEP` 0 files, `ExtendedIntegralCanonicalModel` 0 files |
| 4.1.3 | Lemma | **P** | `Siegel` 21, `dividedPower` 10 (adjacent only) |
| 4.2.2 | Proposition | **NR** | no trace |
| 4.3.10 | Proposition | **NR** | no trace |
| 5.1 | Theorem | **NR** | no trace |
| 5.3.2 | Lemma | **P** | `dividedPower` 10 (adjacent) |
| 5.3.3.1 | Lemma | **NR** | no trace |
| 5.4.8 | Lemma | **NR** | no trace |
| 5.6.1 | Corollary | **NR** | `formalImmersion` 0 files |
| 5.6.2 | Corollary | **NR** | `EEP` 0 files |
| 5.7.1 | Theorem | **P** | `KillingForm` 5, `ZariskiClosure` 16 (adjacent) |
| 5.7.2.1 | Lemma | **P** | `traceForm` 3 (adjacent) |
| 5.8.1 | Definition | **B** | `GoodEmbeddingBoundary.IsGoodEmbeddingWithRespectTo` — abstract Prop field (59 files) |
| 5.8.3 | Definition | **B** | `IsGoodLatticeWithRespectTo` — perfect-form half real, reductive-closure half external (26 files) |
| 5.8.4 | Proposition | **NR** | no trace |
| 5.8.6 | Corollary | **NR** | `veryGood` 0 files |
| 5.8.7 | Corollary | **NR** | `veryGood` 0 files |
| 5.8.8 | Corollary | **NR** | `Milne` 2 files, prose only |
| 6.2.2 | Theorem | **NR** | `EEP` 0 files |
| 6.2.2.1 | Proposition | **NR** | no trace |
| 6.2.2.1.1 | Corollary | **NR** | no trace |
| 6.2.2.2 | Corollary | **NR** | no trace |
| 6.2.4 | Corollary | **NR** | `EEP` 0 files |
| 6.2.4.1\* | Corollary | **NR** | `quasiStronglySmooth` 0 files |
| 6.3.1 | Lemma | **NR** | `EEP` 0 files |
| 6.4.1\* | Theorem | **P** | `preabelian` 83 files, but no theorem of this statement |
| 6.4.2 | Theorem | **P** | `abelianType` 4 files (adjacent) |
| 6.4.2.1\* | Corollary | **NR** | `quasiStronglySmooth` 0 files |
| 6.4.2.2\* | Corollary | **NR** | `EEP` 0 files |
| 6.4.4\* | Theorem | **NR** | no trace |
| 6.4.5 | Lemma | **NR** | no trace |
| 6.4.5.1\* | Corollary | **NR** | no trace |
| 6.4.10\* | Criterion | **NR** | `SEP` 2 files only |
| 6.5.1.1 | Theorem | **NR** | no trace |
| 6.6.2 | Proposition | **NR** | no trace |
| 6.7.2 | Lemma | **P** | `hyperspecial` 23 files (adjacent) |
| 6.8.1 | Lemma | **NR** | no trace |
| 6.8.2 | Criteria | **NR** | `compactification` 1 file |
| 6.8.3 | Corollary | **NR** | `compactFactor` 2 files |
| 6.8.5 | Fact | **NR** | no trace |

## 6. The 33 cited items, with fidelity verdicts

`V` = verified in this pass; `C` = citation context inspected only.

| Va3 | Sites | Verdict |
|---|---|---|
| 2.4 — maps of Shimura pairs | 16 | **DRIFT** (V). `MapsDatum` excludes three map directions by `False`; `packageMap` dispatches on datum labels and never uses the actual group morphism |
| 2.11 — smooth subgroups | 1 | **Not formalized** (V). Docstring quotation only |
| 3.2.2.1 / 3.2.2.3 — healthy ascent, stability | 21 / 4 | **Assumed** (V). The `ascend` / `restrict` fields of `HealthyRegularBaseChangeTheorem`; proved only for the smooth and étale classes |
| 3.2.3 — **integral canonical model** | **473** | **DRIFT** (V). Three non-equivalent fragments; none carries the away-from-`p` group action, its continuity, generic equivariance, or the smooth finite-type quotient presentation |
| 3.2.3.3 — WEP/SEP base change | 87 | **Substantially represented and proved** (V). `hasExtensionProperty_baseChange`, `hasExtensionProperty_descent` and the descent lemmas are real theorems |
| 3.2.13 | 12 | Cited; representation **not verified** (C) |
| 3.2.17 — Faltings' theorem | 12 | **Assumed**, and cited to the section Vasiu later corrected (purity paper `math/0209095`, Prop. 4.1) without citing the correction |
| 3.4.1 — EP of the normalized closure | 22 | **Conditional reduction** (V). Reduces EP to ambient EP plus `NormalizationLiftsHealthyRegular`, undischarged |
| 3.4.4 | 7 | Cited in docstrings; **not verified** (C) |
| 3.4.5.1 | 1 | **Not formalized** (V). Docstring quotation |
| 6.1.2\* | 77 | **Assumed, not proved** (V). Enters as hypothesis fields; starred in the source |
| 6.2.3 — transfer lemma | 50 | **DRIFT / misattribution** (V). `Va3Lemma623TransferTheorem` states GST §8.2.4's conclusion, not 6.2.3's `iff` about EP-existence for two quadruples with the same derived group; the strict-henselization component clause is absent |

Remaining cited items (`1.2`, `2.9`, `3.2`, `3.2.1`, `3.2.2`, `3.2.3.1`,
`3.2.3.2`, `3.2.3.4`, `3.2.4`, `3.2.6`, `3.2.7`, `3.2.9`, `3.2.13.1`, `3.2.14`,
`3.2.15`, `3.4`, `3.4.5`, `6.1`, `6.2`, `§2.1`) are notation blocks, remarks and
subsection headers; `§2.1`'s topological-group clauses **are** proved
(`primeToPGroup` topological, locally compact, totally disconnected).

## 7. Net coverage of `Va3_2003.tex`

| Status | Count |
|---|---|
| Substantially represented **and proved** | **1** (3.2.3.3 and its base-change/descent theory) |
| Conditional reduction, hypothesis undischarged | 1 (3.4.1) |
| Represented as a named external boundary | 5 (2.3, 3.2.2.1, 3.2.2.3, 5.8.1, 5.8.3) |
| Represented but drifted | 3 (2.4, 3.2.3, 6.2.3) |
| Assumed as a hypothesis field | 2 (3.2.17, 6.1.2\*) |
| Adjacent material only | 8 |
| Docstring quotation, no predicate | 3 (2.11, 3.4.4, 3.4.5.1) |
| **No representation of any kind** | **43 named results + 184 unnamed numbered blocks** |

## 8. What the FLT donor already provides

`~/Downloads/fermats-last-theorem-main.zip` is a **complete, kernel-verified
Lean 4 proof of Fermat's Last Theorem**: 60,475 modules, `fermat_last_theorem`
depending on exactly `propext, Classical.choice, Quot.sound`, re-checked by
`leanprover/comparator` and independently by the `nanoda` kernel
("Checked 1052234 declarations with no errors"); no `axiom`, `sorry`,
`native_decide`, `unsafe` or `partial def`. Apache 2.0. This repository already
reuses it — see `FLT_REUSE_LEDGER.md` and the 42 modules in
`RequestProject/External/FLT/`.

Declaration-level search over all 60,474 extracted `.lean` files:

| Needed by Vasiu | Donor files | Status |
|---|---|---|
| Néron models | **11,973** | **present at scale** |
| Formally smooth | **973** | **present at scale** |
| Dieudonné modules | **862** | **present** (deformation-theoretic, Cerednik–Drinfeld / modularity-lifting context) |
| Abelian schemes (`PolarisedAbelianScheme`, `AbelianSchemePropertyBundle`) | **868** | **present**, real structures over actual `Scheme`s |
| Good reduction | **1,413** | **present** |
| Moduli | **1,042** | **present** |
| p-divisible groups | **333** | **present** |
| Shimura | 88 | partial |
| — | | |
| `healthy` / healthy regular | **0** | **absent** |
| `extension property` | **0** | **absent** |
| `codimension` (for codim-≥2 extension) | **0** | **absent** |
| `crystalline` | **0** | **absent** |
| `semiabelian` | **0** | **absent** |
| `integral canonical model` | **0** | **absent** |
| purity (Vasiu's sense) | 7 hits, **all incidental** | **absent** |
| Néron–Ogg–Šafarevič | 2 hits, both `tateAgreement` | **absent** |

**The donor supplies the substrate, not the Vasiu layer.** Abelian schemes,
Néron models, p-divisible groups and Dieudonné modules exist in industrial
quantity. Healthiness, the extension property, codimension-2 extension,
crystalline cohomology and the integral canonical model — the entire specific
apparatus of this paper — do not.

### Toolchain gap

| | Lean |
|---|---|
| This repository | **4.28.0** |
| Donor corpus | **4.33.1** |
| Imperial `FLT-main` | 4.32.0-rc1 |

Five Mathlib minor versions. Current practice is to back-port minimal dependency
closures (done for 42 modules), which is cheap per item and unbounded in
aggregate.

## 9. Work estimate

### 9.1 Prerequisites (not source results)

| Task | Estimate | Confidence |
|---|---|---|
| Port `4.28.0 → 4.33.1` to reach the donor, or continue selective back-porting | **1–3 months** | Medium; feasibility demonstrated by the existing 42 ported modules |
| Definitional layer: EEP, p-healthy, strongly smooth, and the abelian-scheme **extension across codimension ≥ 2** that *defines* healthiness. Donor supplies the abelian schemes; the extension theorem is Vasiu's own purity paper `math/0209095` Prop. 4.1 / Thm. 1.3, held in `references/vasiu/` | **3–6 months** | Medium-low |

### 9.2 The source results

**~53 results need new proof**: 43 with no representation, 5 boundaries to
discharge, 3 drifted to redo, 2 assumed as hypothesis fields (3.2.17, 6.1.2\*),
1 conditional reduction to close — less the definitions absorbed by §9.1.

Calibration: the one result done properly, `3.2.3.3`, cost **~2,257 lines**
across five modules including a named boundary proved for the smooth and étale
cases. These are research-paper results, **2–6 weeks each**.

| Block | Results | Donor helps? | Estimate |
|---|---|---|---|
| Ch. 3–4, scheme-theoretic | ~17 | Yes — Néron, formally smooth, abelian schemes | **1–1.5 person-years** |
| Ch. 6, gated on EEP and the ICM construction | ~22 | Partly | **1.5–2.5 person-years** |
| Ch. 5, Hodge cycles and crystalline tensors | ~14 | **No** — donor has 862 Dieudonné files but **zero** crystalline | **1.5–3 person-years** |

### 9.3 Totals

| Scenario | Scope | Estimate | Confidence |
|---|---|---|---|
| **A** | Make the repository's claims match its contents: honest labels, control-plane reconciliation, citation repair, scope statement | **4–6 weeks**, 1 person | High |
| **B** | A + prerequisites + Ch. 3–4 + Ch. 6. Coverage to roughly 40 of 54 named results, boundary honestly drawn at crystalline | **2.5–4.5 person-years** | Medium-low |
| **C** | Source-faithful Theorem 2, all chapters | **5–9 person-years** — a team of 3–4 over 2–3 years | Low-medium |

Scenario A is independent of everything else and should not wait.

## 10. Confidence and what would change these numbers

- The **Chapter 5 band is the least reliable**. Crystalline cohomology is absent
  from both Mathlib and the donor, and Vasiu's Method I rests on it. If the
  project's actual route (modular `A1` via GST §8.2.4) does not need Chapter 5
  in full, Scenario C drops toward the low end of Scenario B.
- **Reuse carries the same drift risk this audit exists to detect.** The donor's
  definitions are specialized choices — `dim_fibre` via `topologicalKrullDim`,
  torsion indexed by `Fin (2g)`, a `RelativeGroupLaw` rather than a group-scheme
  structure. Adopting them wholesale could import object substitution from the
  donor side. Each reused definition needs the same fidelity check applied here.
- **"No representation" means no citation and no concept hit.** A result could
  in principle be formalized under vocabulary neither search anticipated.
- Two cited rows (`3.2.13`, `3.4.4`) remain unverified.
- This censuses `Va3_2003.tex` only. GST (`GST_src/ST.tex`, 43 citation sites,
  §8.2.4 load-bearing) and the later *Good Reductions* papers were not censused
  item by item.

## 11. Corrections log

Errors made and corrected while producing this report, recorded so they are not
repeated:

1. **"Mathlib has zero abelian schemes, therefore the path is gated by a
   multi-year library."** Measured Mathlib only; ignored the donor and this
   repository's own `External/FLT/` tree and `FLT_REUSE_LEDGER.md`. The gate
   does not exist.
2. **"Vasiu's deferred manuscripts never appeared."** Reached from one
   summarised fetch of the author's homepage. The full arXiv record (49 entries)
   shows the deferred mathematics was substantially completed by Vasiu himself
   in papers this repository already holds.
3. **"No module cites the later source."** The Lean cites GST §8.2.4 in **43**
   places and `SOURCE_LEDGER.md:152` records that it completes
   `[Va3, Thm. 6.1.2*]` for `D_n^H`, `p ≥ 5`.
4. **A phantom structure.** An earlier draft quoted a `ModelGeometryBoundary`
   with abstract `IsProEtaleCover` / `icm_smooth` fields. No such declaration
   exists in this tree; it was a stale reading from a different checkpoint.
5. **"Assumes ICM to prove ICM is circular."** Va3 3.4.1 and 6.1.1 *assume* an
   ambient integral canonical model. The hypothesis is source-faithful.
6. **The K(3) suspicion.** *Good Reductions I* §1.1 and §2.1 explicitly permit
   `N = 3` coprime to `p` as a good finite quotient, and EP is a property of the
   limit. The level-three no-EP theorem is what the source predicts.
7. **A mis-typed population.** The first census excluded `3.2.3` — the
   most-cited item in the paper — because it is a numbered block titled
   "Definitions" rather than a `\Proclaim{... Definition.}`.
8. **Citation absence read as representation absence.** `5.8.1` and `5.8.3` are
   represented without citing their numbers.

The common mechanism in 1, 4 and 8: inferring a conclusion from the shape of a
name or signature without following it to the definition. That is the same
failure mode this report attributes to the formalization.

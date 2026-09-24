# Iteration 1 review: mathematical gaps found, and the iteration estimate

Date: 2026-09-24.  Branch `claude/vigilant-feynman-rglq6l`, commits `1044e1e` … this note.
Ledger of record: `TASK_STATE.md` (2026-09-24 checkpoint, three rounds).

## 1. What "one iteration" means

**Iteration 1** is the whole update cycle since work moved to the cloud environment on
2026-09-24: baseline `ba10fd1` (the 2026-09-22 hostile audit) to the commit of this note.
Measured:

| Measure | Iteration 1 |
|---|---|
| Commits | 11 before this note |
| Wall-clock span of the commits | about 10.5 hours (06:43–17:06 UTC) |
| New Lean modules | 19 (about 2,770 lines, 116 top-level declarations) |
| Modified Lean modules | 34 |
| Lean lines added / removed | about 3,200 / 290 |
| Whole-project builds | none (focused per-module builds only, per `AGENTS.md`) |

One-time costs inside iteration 1: building Mathlib `v4.28.0` from source (the cache hosts are
blocked by the network policy), reviewing and merging the external Tier A archive, and
rebuilds of import cones of several hundred modules, including 86 stale modules rebuilt after
comment-only edits of low-level files.

### What iteration 1 delivered

* **Claims match code (audit Tier A; second-audit labels).** Tier A complete; labeling findings
  N01–N03, N07, N09, N12–N14 fixed.
* **Statements real data can satisfy (Tier B, partial).** The extension property is placed on
  the all-level object (`AllLevelCoverWithEP`, `IsFiniteLevelOfICM`,
  `TargetMConclusionSourceFaithful`, corrected GST 8.2.4).  The extension-property half of the
  corrected Va3 6.2.3 transfer is now a theorem of the base model's corrected clause
  (`Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry`); for the modular pilot it comes from
  the carrier alone (`ofPrimeToP_sourceFaithfulTransfer`).
* **Theorems that were inputs.** Flatness and surjectivity of limits of étale towers (affine
  levels, then affine transitions); the pro-étale clause of [Va3, 3.2.3 2)] from the limit
  clause at every level; lifting through relative normalizations and [Va3, 3.2.3.1 5)] for the
  smooth test class; the true (split) case of [Va3, 3.2.3.1 6)].  K-CERT residual: 10 → 9
  clauses.
* **Source check.** S1 mechanism pinned down; S2 found (§2).

Not changed by iteration 1: the roadmap counters (`HonestM1Witness` anti-vacuity 12 / 14; Va3
source inputs eliminated from the final witness interface 0 / 17).  The corrected route
(`ofGeometry`) exists but is not yet wired into the witness.

## 2. Mathematical gaps found in the process

### 2.1 Gaps in the source (`Va3_src/Va3_2003.tex`)

**S1 — Va3 3.2.3.1 6) is false in the descent direction** (first recorded by the 2026-09-22
audit; mechanism established in iteration 1).

* Claim (l. 1653): for a pro-étale cover `Y₁ → Y`, `Y₁` has the extension property iff `Y` has.
* Vasiu cites 3.2.2 4) C), which concerns the healthiness of **test schemes** under pro-étale
  covers.  That transfers to targets for ascent.  For descent, a test morphism `Z_K → Y_K`
  pulls `Y₁ → Y` back only to a cover of `Z_K`, which may be ramified along the special fibre
  of `Z` (codimension one); purity does not extend it to a cover of `Z`.
* Counterexample: `𝓜 → 𝓜/K(3)^p` for modular curves.  `𝓜` has the extension property; the
  level-three quotient does not — machine-checked as
  `StandardModularLevelThreeNoExtensionProperty.not_hasExtensionProperty_modularIntegralLevelThreeModel`
  (axioms `propext`, `Classical.choice`, `Quot.sound`).
* Impact on the source: none found.  Vasiu's 6.2.3 descends only along covers coming from an
  étale extension of the base ring (3.2.2 4) B)), which is valid.  Impact on this repository:
  the old input field `T`; the corrected route does not use it.

**S2 — missing hypothesis in the proof of Lemma 6.2.3** (found in iteration 1).

* In the direction "`(G₁,X₁,H₁)` has an integral canonical model ⇒ `(G₂,X₂,H₂)` has one"
  (l. 4712), effectiveness of the Galois descent of `𝒞''_p` is justified by "[Mu1, p. 112]"
  (Mumford, *Abelian varieties*: the quotient by a finite group exists when every orbit lies
  in an affine open).
* That needs the orbit condition, in practice quasi-projectivity of the finite levels — which is
  exactly how Vasiu justifies the same citation in 6.2.2 A) (l. 4587).  Lemma 6.2.3 does not
  assume it, and 3.2.3.2 "Expectation iii)" (l. 1696) lists effective Galois descent without
  quasi-projectivity as unproved.
* Impact: not load-bearing for Theorem 2 — in the proof of 6.4.1 (l. 4840) the models to
  which 6.2.3 is applied are carried along as pro-étale covers of quasi-projective smooth
  schemes.  The repository's descent (`Va3EffectiveGaloisComponentDescent`) runs in the GST
  §8.2.4 direction and proves the orbit condition (`componentAction_orbit_hasAffineOpen`).

**Acknowledged by the author.**

* Step B of the proof of Faltings' theorem in 3.2.17 reproduces an erroneous argument; corrected
  in A. Vasiu, *A purity theorem for abelian schemes*, Michigan Math. J. 52 (2004),
  arXiv `math/0209095`, Prop. 4.1 (second 2026-09-20 audit, N07; not re-read here — the local
  extract is not checked in).
* Theorems 2 and 3 are starred: proved in the 2003 text for abelian type and "the generic
  situation"; the remaining preabelian cases depend on 6.1.2, deferred to toroidal
  compactifications (l. 548).  The modular pilot is of abelian type.

### 2.2 Errors in this repository's own mathematics

* **Extension property at finite levels.**  Assumed in the M1 target, `hep`, `coverModel_isICM`,
  `baseModel_isICM` and the field `T`; false for non-compact data (the counterexample above).
  Iteration 1 derived the extension-property half of the transfer without it; the geometric
  half of the Va3 6.2.3 chain still consumes it.
* **Remark 3.2.15 formalized with the wrong hypotheses.**  Va3 3.2.15 (l. 2012) assumes
  integral canonical models — all-level objects — and concludes about the finite quotients
  `𝓜/H₀`; `Va3Remark3215CompactLevelOpenClosed` is indexed by finite-level ICM proofs (with the
  extension property), which real data cannot supply.  Its fields are pure geometry.
* **The component step puts all-level properties on finite-level objects.**  Vasiu's `𝒞_p` is an
  all-level component with the extension property; in the corrected route the descended
  component is finite-level, yet its stabilizer action is built by extension through its
  extension property (`descendedStabilizerAction`).
* **Transition surjectivity from connectedness** (fixed in iteration 1): finite-level Shimura
  varieties are not geometrically connected in general; surjectivity is now derived from the
  quotient projections.
* **The `ofPrimeToPFull` production is vacuous**: it requires Mathlib smoothness of the full
  all-level object, which the repository refutes (`FullPrimeToPICM.not_smooth_model`).
* **FLT route in external feedback**: `Γ₀`-type levels contain the upper unipotent subgroup and
  are not cofinal, so their limit is not `𝓜` without full level-`N` structure.  Not checked
  against the donor's definitions (not in this checkout).

### 2.3 Checked and found sound

Va3 3.2.3.1 5) (machine-checked for the smooth test class); the pro-étale clause of 3.2.3 2) as
a consequence of the limit clause and the finite étale tower (machine-checked); Va3 6.2.3 keeps
the extension property on all-level objects throughout; the purity argument of 3.2.3.2 a) is
plausible as written.

### 2.4 Limits of this check

Read closely: Va3 3.2.2 4), 3.2.3.1, 3.2.3.2, 3.2.14–3.2.15, 6.2.2 A), 6.2.3.  Not censused line
by line: GST §8.2, Vasiu's later papers.  Only S1's counterexample is machine-checked; S2 is a
reading of the proof text.

## 3. Estimate of the remaining iterations

Unit: one iteration as measured in §1.  Calibration: iteration 1 closed two medium edges for
which Mathlib had the infrastructure (flatness of tower limits; lifting through
normalizations), one small one (the pro-étale clause), the corrected-predicate scaffolding, and
a large truthfulness pass.  Future iterations carry fewer one-time costs but face edges where
Mathlib lacks infrastructure.  Ranges are wide on purpose; confidence is low-to-medium and
falls with distance.

| Block | Content | Iterations |
|---|---|---:|
| **A. Corrected spine** | Geometry of Va3 6.2.3 without finite-level extension properties (level-consistent component step, Remark 3.2.15 restated, stabilizer action by lifting); retype `CorrectedPreabelianTransferData`, `M1Production`, the spine and `HonestM1Witness`; `hrestrict`; level-indexed generic objects (audit items 2c, 7) | 2–4 |
| **B. Modular carrier (K-CERT)** | Modular curves `Y(N)` over `ℤ_(p)`: smooth, finite étale level-forgetting maps (FLT backport from Lean 4.33 — at least 189 modules for one level, 581 for smoothness — or a direct construction; the donor has no `N ∣ M` maps); Hecke action of `G(𝔸_f^p)` on `𝓜` and the quotient universal property; level-wise extension (Néron–Ogg–Šafarevič at full level); level-three identification | 9–20 |
| **C. M1 closure** | Production and witness from the carrier; cover presentation (Va3 6.1.2 for the modular cover); milestone regressions R6/R7 | 1–3 |
| | **M1 with the smooth test class** (A+B+C) | **12–27** |
| **D. Healthy-regular class (Tier D)** | Regular ⇒ normal (not in pinned Mathlib); abelian schemes and extension across codimension ≥ 2 (Vasiu 2004 purity); Faltings' theorem; extension property of `𝓜` for the healthy-regular class | 6–15 |
| | **Source-faithful M1** | **18–42** |
| **E. M2-DH** | `D_n^H`, `n ≥ 4`, with the Hodge-type integral canonical model as external input (current architecture): datum, Hodge cover and good embeddings (Va3 6.4.2, 6.5–6.6), levels, source package on actual objects, passage to abelian type (6.2.2, 6.2.2.1) | 20–45 |
| | **Through M2-DH** | **38–87** |
| **F. Full source-faithful Theorem 2** | Hodge-type existence (Va3 Theorem 1, Ch. 4–5: crystalline theory, absent from Mathlib and the FLT donor); 6.1.2 via toroidal compactifications for the non-abelian preabelian types (starred and incomplete in the source itself) | 40–100 |
| | **Everything (audit scenario C)** | **roughly 80–190** |

Cross-check: `VASIU_SOURCE_COVERAGE_AND_WORK_ESTIMATE_2026-09-20.md` puts scenario C at 5–9
person-years.  If one iteration is worth about one to one-and-a-half expert person-months,
that is roughly 40–110 iterations; the bottom-up range above is higher at the top end because it
charges for infrastructure (moduli of elliptic curves, abelian schemes, crystalline theory,
toroidal compactifications) that pinned Mathlib does not have.

### Effect of the FLT donor

The table above already uses the donor (`anthropics/fermats-last-theorem` at `aa2d8b3`, Lean
`4.33.1`) for block B, **backported** to this project's Lean/Mathlib `v4.28.0`.  The other
route is to **upgrade** this project to the donor's toolchain, so that donor material is
imported rather than rewritten.  What the donor supplies and lacks is taken from
`K_CERT_DONOR_AUDIT.md` and `docs/FLT_DONOR_PORT_COST_2026-09-22.md`.

| Block | Donor supplies | Donor lacks | Backport | Upgrade |
|---|---|---|---:|---:|
| A. Corrected spine | nothing relevant | all of it (this project's Va3 6.2.3 chain) | 2–4 | 2–4 |
| B. Modular carrier | single-level moduli packages; smoothness over the fraction field; flatness over a DVR; `GL₂` relabelling; Néron infrastructure; torsion specialization | `N ∣ M` level maps; possibly a cofinal family of levels (full level `N`); smoothness over `ℤ_(p)`; the all-level object with its Hecke action and quotients | 9–20 | 5–12, plus 2–4 for the upgrade |
| C. M1 closure | — | — | 1–3 | 1–3 |
| D. Healthy-regular class | abelian schemes, Néron models | the purity theorem (extension across codimension ≥ 2); regular ⇒ normal | 6–15 | 5–12 |
| E. M2-DH | the Siegel fine moduli scheme (ambient model) | Hodge cycles, good embeddings, the Va3 §6 source package | 20–45 | 18–40 |
| F. Hodge-type existence and 6.1.2 | nothing (no crystalline theory, no toroidal compactifications) | all of it | 40–100 | 40–100 |
| **M1, smooth test class** | | | **12–27** | **10–23** |
| **Everything** | | | **roughly 80–190** | **roughly 70–175** |

So the donor saves about 10–15% even on the upgrade route.  For M1, the missing pieces (level
maps, the all-level object, the Hecke action) are exactly what the donor lacks; for the whole
programme, block F dominates and neither Mathlib nor the donor covers it.  The 40–110 figure of
the cross-check above is the donor-aware person-year estimate of the 2026-09-20 document
converted to iterations; it is lower mainly because it does not charge separately for missing
infrastructure (moduli of elliptic curves, crystalline theory, toroidal compactifications).

Caveats: whether the donor's levels (`Γ₀`-power × level-`ℓ`, as recorded) can form a cofinal
family is unchecked; if not, block B loses much of the donor's help.  About a third of
iteration 1 went to one-time costs, so later iterations may be larger, which could lower every
range by roughly 20–30% without changing which block dominates.

**What moves these numbers.**

* Toolchain: upgrading the project to the FLT donor's Lean/Mathlib (repo estimate 1–3 months,
  roughly 2–4 iterations) could shrink block B substantially; backporting keeps it large.
* Build cost: the 8,000-line transfer file takes about 23 minutes; comment edits in low-level
  files cascade into rebuilds of hundreds of modules.  Splitting large files and not touching
  low-level files casually saves time in every iteration.
* Source risk: further S1/S2-type findings, and 6.1.2 being incomplete in the source, can add
  genuine new mathematics.

**Suggested scope for iteration 2.**  Block A: restate Remark 3.2.15 without the false indices,
build the compact-kernel action by lifting through the normalization, and wire `ofGeometry`
into a corrected witness — the first change to the "0 / 17" counter.  In parallel, settle the
FLT route for block B by inspecting the donor's level definitions (`rigidDataPow`,
`gamma0PowComponent`) for cofinality.

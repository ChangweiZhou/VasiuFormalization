> **Revision 5 supersession notice (2026-08-27):** This directory is a
> historical report archive, not current project policy. Completion claims,
> global gate instructions, and the old reductivity/hyperspecial semantics in
> these reports are withdrawn where they conflict with the repository-root
> `PROJECT_STATUS.md`, `CURRENT_FRONTIER.md`, and the Revision-5 roadmap. The
> global audit/report subsystem is retired.

This project was edited by [Aristotle](https://aristotle.harmonic.fun).

To cite Aristotle:
- Tag @Aristotle-Harmonic on GitHub PRs/issues
- Add as co-author to commits:
```
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```

# Formalization of Vasiu's integral canonical models — the §6.8.1 local Kummer slice

This project formalizes, in Lean 4, part of Adrian Vasiu's construction of
integral canonical models of Shimura varieties (`Va2_2003.tex` = arXiv
`math/0307098`; corrections/scope from `tri_2008.tex` and arXiv `0811.2970`).

* **Lean toolchain:** `leanprover/lean4:v4.28.0` (see `lean-toolchain`).
* **Mathlib:** `v4.28.0` (see `lakefile.toml`).
* **Soundness:** the tree contains no `sorry`, `admit`, unsafe declarations, or
  custom axioms.  The principal new theorems verify using only standard
  Lean/Mathlib principles — `propext`, `Classical.choice`, and quotient soundness
  (`Quot.sound`).

## Three closure targets — read this before any status claim

Nothing in this repository may be described as "complete" without saying which
of the following is meant.

* **Target H — hygiene.**  No hidden semantic-vacuity pattern in public
  endpoints, no unexplained bare proposition fields, no discarded load-bearing
  computations, no reflexive or conclusion-equivalent interfaces, no unreviewed
  projection-only or `rfl` theorem presented as mathematics.  *In progress,
  now machine-enforced.*
* **Target O — honesty.**  Public theorem names match their formal scope, every
  endpoint is classified, source records exist, scope restrictions live in
  types, and build/axiom claims are reproducible.  *In progress, now
  machine-enforced.*
* **Target M — mathematics.**  Actual Shimura data, algebraic groups or group
  schemes, reflex fields, integral models and integral canonical models
  instantiate the abstract signatures, and the Moonen-facing endpoints are
  applied to those objects.  **Target M is open.**  No endpoint in this
  repository is a theorem about actual Shimura varieties.

Accordingly, every Moonen-facing endpoint is classified `blueprint` (see
`AUDIT/gate_report.md`): it specifies *what must be supplied* to prove the
corresponding claim, and it is quantified over abstract semantic signatures
whose meaning the caller chooses.

## Current status wording (authoritative)

```text
The Moonen layer remains a compiled blueprint.
The trivial model demonstrates semantic trivializability of the abstract layer.
The toy model demonstrates only that the framework can express nontrivial
predicates.
No intended Shimura-theoretic semantic instance has been constructed.
```

## Authoritative status document

`PROJECT_STATUS.md` is the authoritative status of this repository.  It records
the classification of every public endpoint, the findings that changed the
mathematics, the source-fidelity position, and the strongest honest summary.
Older reports carry a status-rollback banner pointing at it.

## Public-surface freeze

Until every Phase 0 gate is green in CI:

```text
NO NEW MATHEMATICAL FEATURE MODULES.
NO NEW MOONEN ENDPOINTS.
NO NEW "FINAL" STATUS DOCUMENTS.
```

Allowed changes: CI/metaprogram gates; audit modules; theorem and structure
refactors required by the gates; status rollback; exact source transcription;
deletion or quarantine of overclaims; construction of the single approved
nontrivial toy model.

The only tracked round metric is **net gate violations closed**.  Lines,
theorem counts and build jobs are not progress.

## Nontrivial toy model (Phase 1 milestone)

```text
TOY MODEL — NOT A SHIMURA-THEORETIC INSTANTIATION.
```

`RequestProject/Concrete/ToyGroupLatticeSemantics.lean` defines, from actual
Mathlib groups, modules, bilinear forms, submodules and homomorphisms, one set
of **provisional proxy semantics** for the good-cover vocabulary:

* `ToyIsGoodLatticeAt` — `p`-saturation of a lattice;
* `ToyIsGoodEmbeddingAt` — injective, with a good lattice;
* `ToyIsCentralExtension` — surjective with central kernel;
* `ToyIsIsogeny` — surjective with finite kernel.

These are **not** asserted to be Vasiu's exact Shimura-theoretic definitions.
They are quarantined in a file that no blueprint signature imports; in
particular `RequestProject/Conditional/HodgeCoverTheory.lean` does not use them.

`RequestProject/Audit/NontrivialToyModel.lean` interprets the abstract
signature `VasiuICM.HodgeCoverTheory` by those proxies and supplies, for each,
a **positive and a negative witness**:

* the standard rank-two symplectic form over `Z` is perfect alternating and its
  double is not — proved against the *global* definition
  `VasiuICM.IsPerfectAlternating` of
  `RequestProject/Concrete/PerfectAlternating.lean`, which after the cluster-1
  architecture inversion is no longer a caller-selected predicate;
* the full lattice is good at `5`; `5Z` is not (and `5Z` *is* good at `3`, so
  goodness genuinely depends on the prime — the explicit nontriviality
  witness);
* the quotient of the symmetric group on three letters by its centre is a
  central extension and an isogeny; the map to the trivial group is neither.

So no predicate of this model is constantly `True`.

```text
This model validates non-vacuity of the framework only.
It is not an interpretation of Shimura varieties.
```

Every declaration there is tagged `@[moonenv_toy_instance]`, and Gate G0
enforces that a toy instance is never also a public endpoint: the toy model may
never upgrade a Moonen endpoint from blueprint status.

## Machine-enforced semantic gates

`./scripts/run_semantic_gates.sh` runs twelve `Environment`-level gates
(G0–G10, plus the whole-project evidence-erasure gate G5a)
over the registered public surface and exits nonzero on any unsuppressed
violation.  See `SEMANTIC_GATE_SPECIFICATION.md`; the generated artefacts are
`AUDIT/gate_report.md`, `AUDIT/gate_report.json`, `AUDIT/axiom_report.md` and
`AUDIT/source_scan.txt`.

The current authoritative, panic-free gate report is
`0 errors / 0 warnings / 113 informational findings`.  The three remaining G5a
authored discarded-evidence classes (deduplicated authored-binder classes, a
conservative proxy for source sites, not a source-site count) were individually
adjudicated as nondefects — two elaborator artefacts of a genuine use via `▸`,
one load-bearing shadowed hypothesis whose deletion was tried and reverted — and
are now registered `@[moonenv_discarded_ok "…"]`, so the gate reports them as
informational **with their reasons printed** in `AUDIT/gate_report.md`.

Target H is therefore **closed as a repository-hygiene target** (0 unsuppressed
errors, 0 unsuppressed warnings).  That is not a mathematical claim: Targets O
and M remain open, and the residual semantic assumptions are disclosed as
informational findings.

**Scope of the warning count.**  `semantic gates: 0 warnings;` the full Lean
build still emits ordinary linter/deprecation warnings that are outside
Target H.  `AUDIT/build.log` contains those Lake/Lean warnings; they are tracked
separately and do not change Target H unless a semantic gate explicitly
promotes them.

### Concrete affine-group layer (current state)

```text
Q-affine-group Hopf carrier foundation: IMPLEMENTED
functor of points:                      IMPLEMENTED
AE.3 Hopf representability pilot:       IMPLEMENTED
Hopf ideals / quotient Hopf algebras:   IMPLEMENTED
closed subgroups / kernels:             IMPLEMENTED
affine-group base change / generic fibre: IMPLEMENTED
generic-fibre extension-contraction:    IMPLEMENTED
public AE.3 diagram migration:          DONE (local groups, descended group,
                                              ambient group, closure data)
flat schematic closure:                 OPEN as source mathematics (flatness
                                              and fibre reductivity remain
                                              external inputs)
```

The implemented items live in `RequestProject/Concrete/AffineGroupHopf.lean`,
`AffineGroupPoints.lean`, `HopfIdeal.lean`, `AffineClosedSubgroup.lean` and
`RequestProject/Conditional/AE3AffineGroupHopfPilot.lean`.  The public AE.3
descent signatures (`LocalAffineGroupDescentData`,
`AffineGroupDescentEffectivity`, `AmalgamatedEmbeddingClosureData`) now use
actual `AffineGroupHopf` objects, actual Hopf ideals, the constructed generic
fibre and the contracted schematic-closure ideal; the old
`SchematicClosure : Set AmbientGL` placeholder is gone.  What that does **not**
mean: the package still supplies the hard geometric inputs (an actual Hopf
closed-subgroup realization of the descended group, its flatness, and the
generic-fibre identity), and the equality with the schematic closure is a
theorem *relative to* those inputs, by extension–contraction and saturation.
Coideal descent is likewise supplied through the actual descended Hopf ideal
and transported across the proved closure equality, not derived from
contraction alone.  See
`PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`,
`POST_PUBLIC_AE3_HOSTILE_AUDIT.md`, `HYGIENE_TARGET_H_CLOSURE.md` and
`DISCARDED_EVIDENCE_BURNDOWN_3.md`; the earlier `41` checkpoint is frozen in
`PANIC_FREE_GATE_BASELINE_41.md`.

`#print axioms` is retained but cannot detect semantic vacuity; Gate G1
(trivial-model susceptibility) is what speaks to that.

## Minimal verification core (current public boundary)

Import `RequestProject.MinimalCore` for the three deliberately separate kernels:

1. the completed-local Kummer/finite-2-group contradiction, plus an explicitly
   conditional finite-level source-derived corollary;
2. forward invariance of the actual projector/Killing degree-four tensors,
   conditional on `EndLieTraceKillingData` (which supplies the finite-free and
   perfect trace/Killing package); and
3. the commutative-ring truncated-exponential one-parameter law, conditional on
   explicit factorial units and `X^p = 0`.

See `MINIMAL_CORE_BOUNDARY.md` and `MINIMAL_CORE_RELEASE_AUDIT.md`.  The
endomorphism-valued truncated-exponential function is not a root subgroup
scheme.  Forward tensor invariance is not integral reductivity or full
admissibility.

## Status (please read)

> **The local valuation obstruction in Vasiu §6.8.1 and the bounded minimal
> kernels listed above are formally verified at their stated interfaces.**

It is **not** the case that the full tame going-up theorem is formally verified:
the global geometric steps (purity of the branch locus, pro-étale globalization,
smoothness/EP descent, ordinary-locus density and component lifting for the
noncompact `D_l^ℍ` cases, and the full Shimura-variety going-up) remain
*conditional* or *open*, stated with accurate hypotheses.  See `LEDGER.md`,
`COVERAGE.md`, and `RequestProject/Open/`.

## The verified local vertical slice (`RequestProject/Verified/`)

The completion standard of this iteration is a theorem over **concrete rings**:

```
generic point of an integral Kummer cover lifts over Frac(R)
   ⇓   (integrality over the integrally closed DVR R)
the lift extends over R
   ⇓
a = 0
   ⇓
R[Z]/(Z^ℓ - u)  is finite étale over R.
```

Dependency graph of the verified layer:

```
  integral_algHom_to_fractionRing_factors      kummerAlgebra_isEtale_of_exponent_zero
  (Priority A: integral algebra maps to             (Priority D: tame Kummer algebra
   Frac(R) factor through R)                          Z^ℓ - u is finite étale)
        │                                                        │
        │  (integrality / DVR extension)                         │
        ▼                                                        │
  generic_kummer_root_forces_exponent_zero                       │
  (Priority B: a generic root b ∈ Frac(R) of                     │
   b^ℓ = u·π^a forces a = 0)                                      │
        │   └── kummer_specialization_forces_exponent_zero       │
        │        (DVR-valued core, §6.8.1)                       │
        ▼                                                        ▼
  ┌───────────────────────────────────────────────────────────────┐
  │  local_kummer_going_up   (§10, completion standard):            │
  │  generic lift over Frac(R)  ⇒  a = 0  ⇒  R[Z]/(Z^ℓ - u·π^a)     │
  │  is finite étale over R.                                        │
  └───────────────────────────────────────────────────────────────┘
                                │
                                ▼   (used by the conditional assembly)
  Kummer.no_vertical_ramification  →  Conditional.tame_going_up_of_density_purity_and_descent
                                            (global inputs: purity / pro-étale / descent)
```

Principal verified declarations:

| Declaration | File | Content (Va2 §6.8.1) |
|---|---|---|
| `Verified.integral_algHom_to_fractionRing_factors` | `Verified/IntegralExtension.lean` | integral `R`-algebra map to `Frac(R)` factors through `R` |
| `Verified.generic_kummer_root_forces_exponent_zero` | `Verified/GenericKummer.lean` | generic (fraction-field) Kummer root ⇒ `a = 0` |
| `Verified.kummer_specialization_forces_exponent_zero` | `Verified/KummerValuation.lean` | DVR-valued Kummer root ⇒ `a = 0` |
| `Verified.kummerAlgebra_isEtale_of_exponent_zero` | `Verified/KummerEtale.lean` | `R[Z]/(Z^ℓ - u)` finite étale (tame `ℓ` a unit) |
| `Verified.local_kummer_going_up` | `Verified/LocalGoingUp.lean` | the full local slice over concrete rings |
| `Kummer.kummerValueGroupIndex_eq` | `Kummer.lean` | value-group index `= ℓ / gcd(ℓ, a)` |

## Repository layout (§14 classification)

* `RequestProject/Verified/` — only concrete proved mathematics (the DVR
  valuation theorem, the fraction-field integrality/factorization theorem, the
  generic-root theorem, the finite-étale Kummer theorem, the restricted local
  going-up theorem).
* `RequestProject/Kummer.lean` — the proved value-group computation and the
  refactored local Kummer model (`LocalKummerData`, with the ramification
  exponent and Kummer unit attached to components, and the tame hypothesis
  `ℓ` a unit).
* `RequestProject/Conditional/` — assemblies depending on unformalized global
  geometry (`tame_going_up_of_density_purity_and_descent`, keyed on purity /
  pro-étale / smoothness-descent / EP-descent inputs).
* `RequestProject/Open/` — precise but unproved statements (noncompact `D_l^ℍ`
  component lifting, §4.3.10 tensor reductivity, §5.4 filtered-crystal fixed
  points, good Hodge covers).
* `RequestProject/{Framework,Bridge,Tensors,Descent,Main}.lean`,
  `RequestProject/AffineDescent.lean` — the abstract structural scaffold of the
  paper (§§1–9); its deep geometric assertions are honest named hypotheses, and
  its genuine logical/arithmetic cores are proved.  These are *conditional* in the
  sense of §14 (the deep inputs are hypotheses), except `AffineDescent` whose
  integrality core is proved.

No `Open` proposition is used in the `Verified` dependency chain
(`RequestProject/Verified/` imports only Mathlib and other `Verified` files).

## Documentation

* `COVERAGE.md` — audit, coverage matrix, `#print axioms` output, missing
  Mathlib infrastructure, directory classification.
* `LEDGER.md` — source ledger for the global ordinary-locus completion
  (monograph §§8.2.2–8.2.4).
* `CHANGELOG.md` — per-iteration record of substantive changes.
* `GATED_RECOVERY_CHECKPOINT_REPORT.md` — reproducible checkpoint of the gate
  framework, the trivial-model certificate, the Claim 5.9.2 erasure audit and
  the toy model.
* `SEMANTIC_DEFINITION_SOURCE_FIDELITY.md` — per-notion audit of the abstract
  semantic vocabulary against Vasiu's source text.
* `GLOBAL_SOURCE_TYPE_CENSUS.md` — field-by-field source-type classification of
  *every* registered semantic signature, with the priority table for future
  repairs.  The statuses are machine-readable
  (`@[moonenv_source_type_status …]`) and are published at the end of
  `AUDIT/gate_report.md`.
* `HYGIENE_TARGET_H_CLOSURE.md` — what Target-H closure does and does not mean.
* `Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md` — comparison of the candidate
  carriers for an actual ℚ-algebraic group, and the selected cluster-4 plan.
* `ARCHITECTURE_INVERSION_CLUSTER_1_REPORT.md` — the one semantic notion
  (perfect alternating forms) moved out of the caller-selected signature into a
  global, source-faithful definition.
* `DISCARDED_EVIDENCE_BURNDOWN_1.md` — first gate-driven defect burn-down: the
  precise whole-project Gate G5a and the removal of the unused
  `set … with h` evidence-erasure cluster (63 → 45 classes *as measured by the
  then-current, since-superseded runner*).
* `DISCARDED_EVIDENCE_BURNDOWN_2.md` — second burn-down, the first measured by
  the panic-free runner: 70 → **41** classes.
* `PANIC_FREE_GATE_BASELINE_41.md` — the frozen, panic-free gate checkpoint
  `0 errors / 41 warnings / 112 informational` taken before the third
  burn-down.
* `DISCARDED_EVIDENCE_BURNDOWN_3.md` — third burn-down: 41 → **3** classes, the
  current live figure.
* `ARCHITECTURE_INVERSION_CLUSTER_3_REPORT.md` — reflex fields as finite
  subextensions of a fixed algebraic closure of `ℚ`, with the actual field
  compositum.

---

This project was edited by [Aristotle](https://aristotle.harmonic.fun).

To cite Aristotle:
- Tag @Aristotle-Harmonic on GitHub PRs/issues
- Add as co-author to commits:
```
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```

## Moonen derived-centre entry point

`RequestProject.MoonenDerivedCentreCore` is the independent entry point for
Vasiu Lemma 3.1.6, the proposed answer to Moonen Problem 5.9.4.  It verifies the
split-torus finite-character-cokernel argument and proves the final logical
assembly relative to exact standard group-scheme interfaces.  See
`DERIVED_CENTRE_REDUCTIVITY_SOURCE_AUDIT.md` for the verified/open boundary.

### Root one-parameter subgroup core

`RequestProject.MoonenRootSubgroupCore` exposes the verified root-`sl₂` → integral nilpotence → natural additive `GL_n` family → primitive-coordinate recovery → surjective polynomial pullback chain. The final determinant-open scheme translation is represented by one exact interface. This does not identify a Chevalley root subgroup and does not resolve Proposition 4.3.10(b) or Moonen Claim 5.9.2.

### Moonen torus-weight core and corrected AE.3 root boundary

`RequestProject.MoonenTorusWeightCore` exposes the verified theorem that a
unit-separated finite spectrum annihilated by its split polynomial yields
integral orthogonal projectors, a direct-sum decomposition, and scalar action
on each summand.  Instantiating these hypotheses from Vasiu's actual Cartan and
root-`sl₂` data remains source-specific.

The root one-parameter closed-immersion conclusion is now indexed by the actual
natural family and explicit polynomial pullback.  Concrete compatibility,
coordinate-ring surjectivity, and universal determinant invertibility feed two
exact standard affine/open interfaces, following Vasiu's corrected AE.3
architecture.  Chevalley root-subgroup identification is not claimed.

### AE.3 elementary `p`-Lie-recoverable torus core

`RequestProject.MoonenPLieRecoverableTorusCore` is the independent public entry
point for the completed elementary one-dimensional AE.3 reconstruction.  It
derives unit separation from character nondivisibility modulo the residue
characteristic, derives integral split-spectrum annihilation from a generic
eigenbasis and injective lattice descent, constructs the integral decomposition,
and recovers each occurring integer character from its differential.  The
finite generated-family refinement and faithful split-torus group-scheme
reconstruction remain the next isolated step.

### AE.3 finite `p`-Lie-recoverable torus family

`RequestProject.MoonenPLieRecoverableTorusCore` now exports both the elementary one-dimensional theorem and the finite generated-family theorem.  The latter derives commuting generator projectors, full-character joint projectors, their integral partition of unity and common decomposition, scalar generator action, and recovery of every full occurring character.  Equality of represented faithful split tori is reduced only to an exact character-action reconstruction interface.  Concrete standard subtori, numerical AE.3 bounds, the mixed range, root-subgroup identification, and SGA 3 generation remain open.

### AE.3 split-torus endpoint repair
The final represented-torus interface now uses the canonical recovered common
integral decomposition and the actual action character on every joint spectral
summand.  Character equality is derived generatorwise from Lie differentials;
faithful represented-torus equality remains relative only to the standard
split-torus reconstruction theorem.  No construction of Vasiu's actual
standard subtori or numerical-bound verification is claimed.

### Current bounded root-family boundary
`RequestProject.MoonenBoundedRootFamilyCore` exports verified degree-`<p`
matrix polynomial representations and the group law as a genuine universal
bivariate polynomial identity.  Coefficient extraction, bounded uniqueness,
and the Chevalley divided-power formula adapter are now complete.  Actual
source instantiation, mixed-range multi-root descent, and SGA 3 assembly remain.

### Represented Lie-action semantic repair (2026-08-02)
The final interface is now `RepresentedSplitTorusLieAction`: each represented torus has actual generator endomorphisms, and its action character is tied to those operators by their action on the common generic basis.  Theorems `actionCharacter_eq_of_lieAction_eq_H` and `recoveredActionCharacter_eq_of_lieAction_eq` recover character functions from equality of these actual operators; `pLieRecoverable_tori_equal_of_lie_equal` then gives equality of faithful represented split tori relative only to the standard faithful-character reconstruction field.  The recovered joint decomposition is unchanged.  Construction of Vasiu's standard subtori, numerical bounds, the range `s ≤ p ≤ 2s`, root-subgroup reconstruction, and SGA 3 assembly remain open.

### Bounded AE.3 root-family algebra
The degree-`<p` universal additive matrix-family argument is complete: exact coefficient convolution yields recursion, derived `p`-nilpotence, equality with the canonical truncated exponential, scalar-extension compatibility, and uniqueness.  The next boundary is construction of the actual represented Chevalley polynomial families and the SGA 3 root-generation step.

### Full extension-algebra bounded-family naturality (2026-08-02)
The bounded additive-family theorem now evaluates at every parameter of every
commutative extension algebra.  Evaluation is natural under arbitrary base
algebra homomorphisms, scalar extension preserves the universal bivariate
identity, and the resulting actual `GL_n` natural family is pointwise the
canonical `rootMatrixOneParameter_natural`.  Bounded uniqueness is verified;
construction from Vasiu's actual represented Chevalley coordinate polynomials
remains open.

### Polynomially represented root-family adapter (2026-08-02)
`RequestProject.MoonenChevalleyRootFamilyCore` now starts from an actual natural
additive `GL_n` family and actual coordinate polynomials.  From an entrywise
degree bound and exact linear coefficient it constructs the bounded family,
derives reconstruction, the universal bivariate group law, identity, and
differential, and proves equality with the canonical truncated-exponential
natural family over every extension algebra.  The remaining standard
representation-theoretic input is that Vasiu's actual Chevalley root-family
coefficients have the stated integral root-string polynomial formulas, degree
bounded by maximal root-string length, and linear coefficient the integral
root vector.

### Integral Chevalley root-string adapter (2026-08-02)
`RequestProject.MoonenChevalleyRootStringCore` starts from the actual normalized
Chevalley natural family and the explicit standard integral divided-power
formula on a finite based direct sum of root strings.  It constructs the
coordinate-polynomial matrix, derives degree `< p` from string dimension
`≤ s ≤ p`, identifies the linear coefficient with the integral root matrix,
and hence identifies the actual family with the canonical truncated
exponential.  A unit terminal adjacent coefficient yields the primitive
coordinate and the existing affine/open interfaces yield closed immersion.
The remaining exact source input is construction of these formula data and the
unit adjacent coefficient for each representation used by Vasiu.  Numerical
torus recovery and SGA 3 overlap generation remain open.

### AE.3 numerical-range boundary (2026-08-02)
`RequestProject.MoonenAE3NumericalRangeCore` defines the finite maximum
`s(H',M)`, proves every standard summand dimension is bounded by it, derives
root-string degree `<p` from `dimension ≤ s ≤ p`, and proves the easy-range
integer nondivisibility consequence from `p>2s` and the standard weight bound.
The same public cone verifies rank-one recovery and recovery of positions
inside a supplied multiplicity-labelled finite-string decomposition.  The
labels themselves are not canonically recovered from `E,F,H`.  Mixed-range
full-character recovery remains conditional/open at the exact signature-descent
and actual-action boundaries.

### AE.3 normalized roots (rescued 2026-08-02)
`RequestProject.MoonenAE3NormalizedRootsCore` exports the verified equality of
actual normalized root families and represented root subgroup functors from
common integral root matrices and supplied Chevalley formula data.  It exports
no reductive-group equality.  The former reflexive SGA 3 wrapper is quarantined;
the exact missing theorem is recorded in `SGA3_BIG_CELL_EXACT_BOUNDARY.md`.
Square-zero conjugation and projector image/kernel splitting are verified;
next-layer replacement is conditional on the explicit kernel-triviality
interface.  Nilpotent induction and smooth group-valued realization remain open.

### Corrected AE.3 and Moonen Claim 5.9.2 (2026-08-03)
`RequestProject.MoonenAE3SpecialFibreCore` and
`RequestProject.MoonenAE3NilpotentTorusAlignmentCore` expose the corrected
special-fibre and nilpotent steps with actual represented objects and concrete
congruence modules. `RequestProject.MoonenClaim592Core` uses the internally
constructed finite affine coordinate-algebra equalizer and an exact indexed
affine-group descent/effectivity interface. **Claim 5.9.2 is reduced to
explicitly named AUTss, maximal-torus, SGA 3, Hopf-descent, smoothness,
reductivity, and closure-density inputs.** The concrete corrected proposition
uses every selected case's overlap evidence; source-specific instantiation
remains outstanding. See `MOONEN_CLAIM_592_FINAL_DEPENDENCY_AUDIT.md`.


## Good-Hodge product status (2026-08-03)

The product reduction represented by an exact source-indexed quasi-product/Segre interface; the final output is assembled in Lean.  This is not classified as a fully internal proof of Vasiu §6.5.1.


## Classical cover and residual target repair (2026-08-03)

The simple classical cover constructors now assemble actual candidate groups,
group homomorphisms, integral alternating forms, submodule lattices and PEL
centralizers, relative to explicitly indexed standard property theorems; no
interface outputs the final cover.  The quasi-product group/datum and
Deligne/reflex/integral portions remain exact source interfaces, while the
linear product form, lattice and Segre map are constructed internally.  The
preabelian source and target normalizations are distinct, and the residual
`D_n^H` transfer is load-bearing for the final target integral canonical model.

## Fixed-semantic good-cover and factored residual endpoint (2026-08-03)

`Conditional/HodgeCoverTheory.lean` now fixes all Hodge-cover semantics before
construction.  The classical source package no longer contains a final cover,
and the Dynkin type definitionally selects a constructed common or nontrivial
`A_l` candidate.  The latter's PEL/two-torus evidence proves an actual output
central-extension field.  The residual GST endpoint is assembled from four
separate target-transfer interfaces.  Exact classifications and dependency
traces are in `MOONEN_FINAL_ADJUDICATION.md`.


## Final type-faithfulness audit (2026-08-03)

The Claim 5.9.5 cone now uses group-valued adjoint and derived operations.
Adjoint identifications are group isomorphisms; derived isogenies are group
homomorphisms satisfying the fixed `IsIsogeny` predicate; and reflex-field
compatibility is equality in one fixed reflex-field-object type.  The corrected
PEL carrier is definitionally the original carrier.  The nontrivial `A_l`
central-extension theorem has no arbitrary map: it applies to
`aNontrivialCentralMap` and requires its actual two-torus/PEL diagram.

Final classifications:
- Problem 5.9.4: **conditional proof relative to named SGA 3
  quotient/properness/closure theorems**.
- Claim 5.9.2: **proved for the formalized corrected AE.3 source package,
  relative to named standard interfaces**.
- Claim 5.9.5: **proved for the formalized nonempty finite-product classical adjoint
  package, relative to named Deligne, PEL, reflex-field, integral-model,
  central-extension, and iterated quasi-product interfaces**.
- Residual preabelian passage: **assembled from the general finite-product classical good Hodge
  cover and four typed GST target interfaces; target geometry remains an exact
  source boundary**.

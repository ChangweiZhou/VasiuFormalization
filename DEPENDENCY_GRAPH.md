# Dependency graph — full-object predicate separation (2026-09-19, third round)

New modules and their dependencies:

```
Conditional/FullPrimeToPQuasiCompact.lean
        ↘
Conditional/FullPrimeToPCanonicalModel.lean   (new)
   ICMGeometry.IsFullPrimeToPCanonicalModel
   IsIntegralCanonicalModel.toFullPrimeToP
   FullPrimeToPICM.isFullPrimeToPCanonicalModel
   FullPrimeToPICM.finiteLevelGeometry / level_isHealthyRegular
        ↘                                   ↘
Conditional/HealthyRegularGenericActionExtension.lean (new)
   (also imports Conditional/CorrectedPreabelianTransferSourceData.lean
    for the compatibility bridge extendGenericAction_eq_ofHealthyRegular)
        ↘
Vasiu/StandardModularVa3FullObjectPredicate.lean (new)
   (imports Vasiu/StandardModularVa3PrimeToPFullProduction.lean)
   ModelGeometryBoundary.IsFullPrimeToPCanonicalModel
   baseModel_isFullICM_of_genericIso / coverModel_isFullICM_of_genericIso
   baseModel_isICM_iff_isFullICM_and_smooth
   not_exists_productionInput_baseModel_eq_of_action_nondiscrete
   not_coverModel_isICM_full_of_action_nondiscrete
   targetMConclusion_ofFullObject
```

No existing module was modified this round, so no earlier edge changed.

---

> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Dependency graph

## Iteration 16 — henselian interface, factor selection, completed base change

New / changed modules (all imported by `RequestProject/Main.lean`):
- `Conditional/StandardHenselianLocalAlgebra.lean` (changed):
  `HenselianFiniteAlgebraDecomposition` now requires `[HenselianLocalRing R]`
  and carries `indexFintype`/`indexDecEq`.
- `Conditional/HenselianFactorSelection.lean` (new): depends on the above.
  ```
  IsLocalRing.isIdempotentElem_eq_zero_or_one
        ↘
  existsUnique_proj_of_map_to_local
        ↘
  factorProjection / factorIdempotent (+ idempotent/orthogonal/sum lemmas)
        ↘
  existsUnique_factor_of_map_to_local        (selection by a map to a local ring)
  HenselianFactorFunctoriality → factorIndexAction   (functoriality package, §4)
  ```
- `Conditional/CompletedLocalBase.lean` (new): `GSTCompletedLocalBaseData` (§5).
- `Conditional/CompletedBaseChange.lean` (new): `CompletedBaseChange`,
  `completedBaseChange_moduleFinite`, `completedBaseChangeSection` (§7).

Downstream consumers of these (completed action/invariants, factor transitivity,
dichotomy, first-bad-stage, local 2-group étaleness) remain OPEN pending a
constructed `GSTCompletedLocalBaseData` instance for the actual stage tower.

---

## Iteration 10 — source-faithful sectioned quadratic stage

New / changed modules:
- `Verified/GaloisPropagation.lean`: `FiniteGroupQuotientData` gains
  `algebraMap_injective`; `fixedRingEquiv` no longer needs `[FaithfulSMul A B]`.
- `Verified/SectionedQuadraticNormalization.lean` (extended): the new chain
  ```
  fractionRing_squareRepresentative
        ↘
  quadratic_squareclass_normalForm → fractionField_quadratic_squareclass_normalForm
                                              ↘
  QuadraticGenericFiberData → exists_adjustedRoot → adjustedRoot_mem_normalization
                                              ↘
  sectioned_second_case_contradiction → section_rules_out_vertical_squareclass
                                              ↘
                        sectioned_quadratic_squareclass_is_unramified  (main target)
  ```
- `Open/SectionedQuadraticTargets.lean` (new): `SectionedFiniteNormalizationSkeleton`,
  `sectioned_quadratic_normalization_isEtale_conjecture`,
  `TwoGroupInvariantTowerData` (backbone = verified
  `finite_twoGroup_has_indexTwo_subnormalSeries`).

---

## Iteration 9 — invariant-ring transitivity, Stage A, 2-group series

New / changed modules:
- `Verified/GaloisPropagation.lean` (rewritten tail): `FiniteGroupQuotientData`,
  `fixedRingEquiv`, `primeTransform_toAlgEquiv_eq_pointwise_smul`,
  `primes_transitive_of_fixedRing`; `FiniteGaloisAlgebraData` now extends
  `FiniteGroupQuotientData` (no `primes_transitive` field), with derived
  `FiniteGaloisAlgebraData.primes_transitive`.
- `Verified/SectionedQuadraticNormalization.lean` (new): helpers +
  `quadratic_squareclass_normalForm`, `sectioned_second_case_contradiction`,
  `SectionedQuadraticNormalizationData`, `SectionedQuadraticNormalizationEtale`.
- `Verified/FiniteTwoGroupSeries.lean` (new):
  `finite_twoGroup_has_indexTwo_subnormalSeries`.
- `Conditional/ComponentwiseKummerInput.lean` (new): `OneKummerLiftPerVerticalComponent`
  and `allVerticalBranchesEtale_of_galois_and_oneKummerLift` (moved from
  `Verified/GaloisElimination.lean`).
- `Open/GSTOrdinaryDensity.lean` (rewritten): `WittLiftPointData`,
  `wittReductionSet`, `GSTCanonicalLiftReductionsDense` (density only).
- Removed: `Open/GSTGaloisTower.lean`.

Key edges (Mathlib):
- `primes_transitive_of_fixedRing` → `Algebra.IsInvariant.exists_smul_of_under_eq`.
- `finite_twoGroup_has_indexTwo_subnormalSeries` → `Sylow.exists_subgroup_card_pow_succ`,
  `Subgroup.normal_of_index_eq_two`.
- `quadratic_squareclass_normalForm` → `UniqueFactorizationMonoid.normalizedFactors`,
  `emultiplicity_eq_count_normalizedFactors`, `prod_normalizedFactors`.

Call-site chain: see `GST_8_2_QUADRATIC_STAGE_AUDIT.md` (deliverable 12).

---

# Dependency graph

## Iteration 8 — Galois-propagation chain and exact call sites

New modules and edges:

```
Verified/AffineEtaleLocus.lean
        └── Verified/GaloisPropagation.lean   (primeTransform, etaleAtPrime_primeTransform,
        │                                    FiniteGaloisAlgebraData, all_branches_etale_of_one)
Verified/FiniteCoverElimination.lean
Verified/LocalKummerPresentation.lean
        └── Verified/GaloisElimination.lean   (imports GaloisPropagation + FiniteCoverElimination
                                             + LocalKummerPresentation)
                └── Conditional/GSTFiniteLevel.lean
                        └── Main.lean
```

Exact "used by" call sites (grep-auditable):

| Verified declaration | used by (call site) |
|---|---|
| `etaleAtPrime_primeTransform` | `etaleAtPrime_of_same_galois_orbit` (GaloisPropagation.lean) |
| `etaleAtPrime_of_same_galois_orbit` | `all_branches_etale_of_one` (GaloisPropagation.lean) |
| `all_branches_etale_of_one` | `allVerticalBranchesEtale_of_galois_and_oneKummerLift` (GaloisElimination.lean) |
| `etaleAtPrime_of_localKummerPresentation` | `allVerticalBranchesEtale_of_galois_and_oneKummerLift` (GaloisElimination.lean) |
| `allVerticalBranchesEtale_of_galois_and_oneKummerLift` | `gst_preabelian_finiteLevel_conditional` (Conditional/GSTFiniteLevel.lean) |
| `finiteEtale_of_purity_and_componentwise_kummer_lifts` | `gst_preabelian_finiteLevel_conditional` (Conditional/GSTFiniteLevel.lean) |
| `gst_preabelian_finiteLevel_conditional` | reachable from `Main` (imports `GSTFiniteLevel`) |

---

Per Section 18 of the iteration protocol.  Nodes are Lean files under
`RequestProject/`; edges are `import`s within the project (Mathlib imports
omitted).  Classification: **Verified** (`Verified/`), **Conditional**
(`Conditional/`), **Open** (`Open/`), **Framework/abstract**.

## Module import graph

```
Verified/KummerValuation.lean      (Mathlib only)
Verified/IntegralExtension.lean    (Mathlib only)
Verified/KummerEtale.lean          (Mathlib only)
        │                                   │
        ├── Verified/GenericKummer.lean ◄───┤ (imports KummerValuation, IntegralExtension)
        │             │
        ├── Verified/LocalGoingUp.lean ◄──── (imports GenericKummer, KummerEtale)
        ├── Verified/RestrictedPurity.lean ◄ (imports KummerEtale)
        └── Verified/BranchLocus.lean ◄────── (imports LocalGoingUp)

Framework.lean                     (abstract; Mathlib only)
        ├── Bridge.lean
        ├── Descent.lean
        └── Conditional/GoingUp.lean ◄────── (imports Framework, Kummer)

Kummer.lean                        (imports Verified/LocalGoingUp)
AffineDescent.lean                 (Mathlib only)
Tensors.lean                       (Mathlib only)

Main.lean                          (imports Framework, Bridge, Tensors,
                                    Descent, Conditional/GoingUp)
Examples.lean                      (imports Conditional/GoingUp, Verified/LocalGoingUp)
Open/OpenProblems.lean             (statements only; imported by nothing)
```

## Verified local dependency chain (`Va2_2003.tex` §6.8.1)

```
kummer_specialization_forces_exponent_zero      (KummerValuation)
        │  (+ integral closure)
        ▼
generic_kummer_root_forces_exponent_zero        (GenericKummer)
        │                                    kummerAlgebra_isEtale_of_exponent_zero (KummerEtale)
        ▼                                             │
local_kummer_going_up  ◄──────────────────────────────┘   (LocalGoingUp)

kummerAlgebra_isEtale_of_exponent_zero
        ├──► kummerAlgebra_formallyUnramified_of_exponent_zero  (RestrictedPurity, bridge)
        └──► (independent) dvr_etale_of_finite_torsionFree_formallyUnramified (RestrictedPurity)
```

## Finite-level density–purity chain (`GST` Cor. 8.2.3; this iteration)

The protocol-Section-15 target chain, with the nodes now present in Lean marked:

```
GST density theorem            (Open.ordinaryLifts_dense_8_2_2)          [O]
        ↓
Witt-vector / canonical lifts  (reduction map in the open statement)     [O]
        ↓
generic lift to normalization  (hlift hypothesis: root over Frac(R))     [C]
        ↓
verified DVR/Kummer theorem    (Verified.local_kummer_going_up)          [V]
        ↓
étale at dense special-fibre points
                               (discharges ∀ y∈U, EtaleAt y)              [V]
        ↓
purity + vertical codim-one lemma
                               (FiniteCoverPurityData.purity_component;   [C purity]
                                Verified.verticalCodimOne_isXkComponent)  [V lemma]
        ↓
finite étale at finite level   (Verified.etaleAt_of_dense_etaleLocus,     [V]
                                Verified.etale_everywhere_of_dense_kummer_lifts)
        ↓
inverse-limit pro-étale tower  (finite étale inverse systems)            [O]
        ↓
smoothness and extension property                                        [C]
```

The abstract Noetherian density-versus-component contradiction is proved in
`Foundations/NoetherianTopology.lean`; the concrete affine finite-cover
elimination over one fixed `A → B` is in `Verified/FiniteCoverElimination.lean`
(see the iteration-7 addendum below).  The existing Kummer theorem
`local_kummer_going_up` is **visibly invoked** inside
`etaleAtPrime_of_localKummerPresentation` (the concrete vertical slice) and inside
the renamed proxy `good_everywhere_of_dense_separate_kummer_lifts`.

## Final principal theorem

`Main.preabelian_conditional` (existence of an ICM for preabelian type) currently
depends on `Conditional.GoingUp` and on the named geometric inputs
(`smooth_of_unramified`, `ep_of_unramified`, density/component-lifting).  It is
therefore **not** yet a `Verified`-only theorem.  Completion (Section 20) requires
the principal theorem to import only `Verified`; that is not yet the case, and is
reported honestly as such.

## Notes

* The `Verified/` subgraph imports only Mathlib and other `Verified/` files and
  has `#print axioms` limited to `propext`, `Classical.choice`, `Quot.sound`.
* `dvr_etale_of_finite_torsionFree_formallyUnramified` (formerly
  `dvr_restricted_purity`) is a reusable affine building block; it is **not** a
  proof of purity, and is not consumed by `Main.preabelian_conditional`.
* `Verified/BranchLocus.lean` was **removed** this iteration: its abstract
  topological content moved to `Foundations/NoetherianTopology.lean` (renamed
  `FiniteCoverPurityData` → `PureBadLocusTopologicalData`), and its Kummer-family
  theorem moved to `Verified/SeparateKummerFamily.lean` (renamed
  `etale_everywhere_of_dense_kummer_lifts` →
  `good_everywhere_of_dense_separate_kummer_lifts`).  The concrete finite-cover
  geometry over one fixed `A → B` is the new iteration-7 layer below.

---

# Iteration 7 addendum: concrete affine finite-cover layer

## Import graph (new files)

```
Mathlib
  └── Verified/AffineEtaleLocus.lean            (EtaleAtPrime, nonEtaleLocus,
        │                                         etaleAtPrime_of_equiv, local-to-global)
        ├── Verified/LocalKummerPresentation.lean  (+ Verified/LocalGoingUp)
        └── Verified/VerticalHeightOne.lean         (generic étaleness, verticality,
              │                                       height-one minimality)
              └── Verified/FiniteCoverElimination.lean
                    └── Conditional/ZariskiNagataPurity.lean
                          └── Conditional/GSTFiniteLevel.lean   ◄── imported by Main
Mathlib
  └── Foundations/NoetherianTopology.lean       (abstract topology proxy)
        └── Verified/SeparateKummerFamily.lean  (+ Verified/LocalGoingUp) ◄── imported by Kummer → Main
Verified/FiniteCoverElimination.lean
  └── Open/GSTOrdinaryDensity.lean  ◄── imported by Main
  └── Open/GSTGaloisTower.lean      ◄── imported by Main
```

## Classification per theorem (protocol §14: imported vs invoked vs required)

Legend: **compiled/imported** = builds and is transitively imported by `Main`;
**invoked** = appears inside another theorem's *proof term*; **required by final
graph** = on the dependency path of the eventual (still-conditional) capstone.

| Theorem | compiled/imported | invoked by (file:line) | required by final graph |
|---|---|---|---|
| `Verified.etale_of_forall_etaleAtPrime` | yes | `finiteEtale_of_purity_and_componentwise_kummer_lifts` (Verified/FiniteCoverElimination.lean, `apply etale_of_forall_etaleAtPrime`) | yes |
| `Verified.nonEtalePrime_contains_uniformizer` | yes | `finiteEtale_of_purity_and_componentwise_kummer_lifts` (Verified/FiniteCoverElimination.lean, `have hπp := nonEtalePrime_contains_uniformizer ...`) | yes |
| `Verified.heightOnePrimeContainingUniformizer_isMinimalOver` | yes | `finiteEtale_of_purity_and_componentwise_kummer_lifts` (Verified/FiniteCoverElimination.lean, `have hmin := heightOnePrimeContainingUniformizer_isMinimalOver ...`) | yes |
| `Verified.heightOnePrimeContainingElement_isMinimalOver` | yes | `heightOnePrimeContainingUniformizer_isMinimalOver` (Verified/VerticalHeightOne.lean) | yes |
| `Verified.etaleAtPrime_of_equiv` | yes | `etaleAtPrime_of_localKummerPresentation` (Verified/LocalKummerPresentation.lean) | yes |
| `Verified.local_kummer_going_up` | yes | `etaleAtPrime_of_localKummerPresentation` (Verified/LocalKummerPresentation.lean) and `good_everywhere_of_dense_separate_kummer_lifts` | yes |
| `Verified.finiteEtale_of_purity_and_componentwise_kummer_lifts` | yes | `Conditional.gst_finiteLevel_conditional` (Conditional/GSTFiniteLevel.lean) | yes |
| `Verified.etaleAtPrime_of_localKummerPresentation` | yes | (leaf; the concrete Kummer↔localization slice) | yes (the vertical slice) |
| `Conditional.gst_finiteLevel_conditional` | yes (imported by Main) | (conditional capstone; consumer of the affine theorem) | yes |
| `Foundations.good_of_dense_goodLocus` | yes | `good_everywhere_of_dense_separate_kummer_lifts` (Verified/SeparateKummerFamily.lean) | no (abstract topology proxy only) |
| `Verified.good_everywhere_of_dense_separate_kummer_lifts` | yes | (leaf; renamed topological-proxy family theorem) | no (separate-family proxy, not the finite cover) |

**Key point (protocol §14):** the affine finite-level theorem
`finiteEtale_of_purity_and_componentwise_kummer_lifts` is **invoked** (not merely
imported) by the conditional `GST` assembly `gst_finiteLevel_conditional`; and the
concrete vertical slice `etaleAtPrime_of_localKummerPresentation` genuinely uses
`etaleAtPrime_of_equiv` + `local_kummer_going_up` and refers to one fixed finite
ring extension `A → B` throughout.  The `Foundations`/`SeparateKummerFamily`
topological lemmas are honest general lemmas that are **not** on the finite-cover
path.

## Iteration 13 — adjacent quotient action chain
`TwoGroupTower` (H_step: normality + relIndex 2)
  → `smul_mem_stage` (normality ⇒ H_i preserves B^{H_{i+1}})
  → `restrictedStageAction` / `restrictedStageHom` (H_i ↷ A_{i+1})
  → `subgroupOf_le_ker` (H_{i+1} acts trivially)
  → `adjacentQuotientAction` (Q_i ↷ A_{i+1})   [minimum target]
  → `adjacent_isInvariant` ((A_{i+1})^{Q_i} = A_i)   [minimum target]
  → `adjacent_isIntegral` (A_i → A_{i+1} integral, via Algebra.IsInvariant.isIntegral)
Downstream (open): selected localizations → decomposition subgroup → order-two
generic fibre → `QuadraticGenericFiberData.ofOrderTwoAut` → `sectioned_quadratic_normalization_isEtale`.

## Conditional completed-local branch (2026-07-15)

`GSTCompletedLocalBaseData`
→ `completedAdjacentAction`
→ `isInvariant_baseChange_of_card_isUnit`
→ henselian factor decomposition/functoriality
→ invariant orbit idempotents
→ `factorIndexAction_isPretransitive`
→ `factorIndex_card_eq_one_or_two`
→ split/trivial factor equivalence with `R`
→ split/trivial factor étaleness.

Pending edge: completed tensor algebra → equivariant completed normalization → normalized fixed-ring identity → first-bad-stage quadratic branch.

## Bottom-base transport and remaining actual-local dependencies (2026-07-18)

Verified chain:

```text
precedingStageEquivBase
  -> fractionRingBaseEquivToBottom
  -> fractionRing_baseMap_compatibility
  -> transportBase_root_sq + transportBase_generates
  -> QuadraticGenericFiberData.transportBaseEquivToBottom
  -> firstBadStage_has_bottomQuadraticGenericFiber
  -> exists_firstBadStage_with_bottomQuadraticGenericFiber
```

The preferred path stops there. The historical horizontal branch

```text
ActualHeightOneQuadraticLocalizationInput.localize
  -> LocalOddSquareclassWitness
  -> quadratic_oddMultiplicity_not_etaleAway
  -> horizontalEven_of_etaleAwayUniformizer_actual
```

is conditional because its first arrow already supplies the application-specific
root, unit, equation, prime-local facts, and étaleness. It is not a dependency
of a source-derived principal theorem. The missing preferred dependencies are
odd UFD square-class localization, fraction-field localization compatibility,
normality pullback, localization commuting with tame invariants, and selected
factor localization comparison.

## 2026-07 local-étaleness correction

`Verified.EtaleAtPrime` now means Mathlib's scheme-theoretic `Algebra.IsEtaleAt`.
The former stronger `Algebra.Etale A_p B_q` condition is retained only as
`StrongEtaleLocalRingMap`; it is not used to define the branch locus. See
`ETALE_AT_PRIME_REFACTOR_REPORT.md` and `LOCAL_ETALE_NOTION_AUDIT.md`.

## Localized product and tame invariant update (2026-07-21)

```text
stageDecomposition
→ localization_pi_equiv_of_algEquiv
→ localization_pi_equiv_finitePi [narrow external]
→ localizedStageDecomposition
→ Algebra.Etale.factor_of_pi_equiv [narrow external factor input]
→ etaleAway_selectedFactor_of_decomposition

adjacentAction
→ localizedAdjacentAction
→ localization_fixedSubalgebra_equiv [narrow external identity]
─X→ localizedAdjacentInvariantEquiv
```

The `X` is the missing injectivity of the raw adjacent structure map.

## Supersession notice — 2026-07-22

Earlier statements that actual one-step descent, reverse étale-away propagation, or the source-derived completed local theorem were blocked are superseded. `ActualEtaleAwayPropagation.lean` proves propagation through all raw stages and actual selected factors, and `SourceDerivedCompletedLocalTheorem.lean` proves `sectioned_finite_twoGroup_completedCover_isEtale_actual`. The narrow standard product and invariant packages remain explicit inputs; construction of the geometric GST raw tower remains outside this result.


## Preferred Witt-density finite-level route (2026-07-22)

The Kummer component surrogate is superseded as the preferred route. The current chain is: Witt reduction density → a Witt point on every special-fibre component → genuine completed tower data → completed selected cover étale → faithful-flat descent → Galois propagation at the reduction point → integral going-up → generalization in the open étale locus → vertical generic branches étale → purity → finite étale finite-level cover. See `RequestProject/Conditional/GSTFiniteLevelFromWittDensity.lean` and `GST_FINITE_LEVEL_FROM_WITT_DENSITY_REPORT.md`. The remaining explicit geometric input constructs `WittLiftToCoverData`; it does not return an étaleness conclusion.


## Frozen source-derived finite-level GST kernel (2026-07-24)

The preferred finite-level boundary is now `gst_preabelian_finiteLevel_sourceDerived`.
`CanonicalWittLiftGeometry.toWittLiftToCoverData` constructs the canonical adapter
internally from primitive lift geometry, the global `TwoGroupTower`, and
`D.toFiniteGroupQuotientData`; oddness over `A` is derived from `IsUnit (2 : V)`.
The raw completed tower and terminal raw comparison are therefore no longer
caller-supplied.  The old arbitrary-adapter theorem remains only as historical
compatibility.  See `MINIMAL_GST_KERNEL_FINAL_AUDIT.md` for the classified
dependency boundary.

## Va3 §6.8 / GST §8.2 source-sized chain (2026-07-30)

```text
GST Theorem 1.6.1
  ordinaryLocusDense + canonicalLift_exists
GST Theorem 1.6.3(a)
  canonicalLift_hasCM
              │
              ▼
Mumford–Tate torus T₃ → pullback torus T₂
              │
GST Lemma 8.2.1
  GSTTorusLiftData
  reciprocity_unramified_lift  [external CFT]
              │
              ▼
torusSpecialPoint_lifts_over_BF
              │
normalization_extension        [Shimura geometry]
              │
              ▼
gst82_ordinary_subset_wittReductions
              │
GSTCanonicalLiftReductionsDense.of_GST82
              │
              ▼
gst_preabelian_finiteLevel_from_GST82
  ├─ actual finite Galois/two-group tower
  ├─ CanonicalWittLiftGeometry (Va3 local branch comparison bundle)
  ├─ generic étaleness
  └─ ZariskiNagataPurityConsequence [external purity]
              │
              ▼
Verified.IsFiniteEtaleAlgebra A B
              │
finite compatible inverse system + quotient/extension inputs
              │
              ▼
gst_corollary_8_2_3
              │
intermediate same-derived-group datum and transfer
              │
              ▼
gst_section_8_2_4_residual_DnH
  (n ≥ 4, residue characteristic ≥ 5)
```

There is no reverse edge from the finite-level conclusion into the GST density supplier. `CanonicalWittLiftGeometry` is downstream local geometry and no longer stands for Proposition 8.2.2. The full sentence ledger and field classification are in `PREABELIAN_VA3_GST_SOURCE_CLOSURE_AUDIT.md`.

## Minimal-core public entry point

`RequestProject.MinimalCore` imports only the completed-local theorem, the
source-derived finite-level theorem, the ring-general forward tensor theorem,
and the truncated-exponential wrapper.  It does not import `RequestProject.Main`.
The three branches remain separate; exact boundaries and conditional inputs are
listed in `MINIMAL_CORE_BOUNDARY.md`.

## Integral tensor-invariance core

`TensorPowerInfinitesimalAction` / `MixedTensorInfinitesimalAction`
→ Hom, adjoint, and finite-free carrier naturality
→ ring-general raw common-kernel core (`RawTensorActionFamilyCore`)
→ mixed-tensor Lie stabilizer
→ trace and actual Killing invariance
→ `EndLieTraceKillingData`
→ derived operator/mixed-tensor compatibility
→ `targetLie_le_derivedOperatorFamily_stabilizerLie`
→ preferred alias `targetLie_le_degreeFourTensorStabilizer_of_perfectForms`.

The old `IntegralAdmissibleBaseTensorInvariance` wrapper is deprecated: its
faithful-flatness, reducedness, and DVR context does not enter the conclusion.

The field-valued quotient/tangent and Hodge branches split off after the raw
common-kernel core and are not prerequisites of the integral conclusion.

## Moonen tensor phase: verified root-string kernel

```text
integral Chevalley root vector from the group scheme                 [OPEN]
concrete generic irreducible root-sl₂ decomposition                   [OPEN]
  + irreducible dimension ≤ p → raising^p = 0 theorem       [EXTERNAL, PRECISE]
  → generic global raising^p = 0                           [VERIFIED]
  → fraction-field and torsion-free lattice descent        [VERIFIED]
  → RootVectorNilpotenceData.of_rootSl2DimensionBound      [VERIFIED]
  → integral truncated exponential and additive/inverse laws [VERIFIED]
  → scalar-extension-natural exponential family        [VERIFIED]
  → represented affine G_a/root subgroup scheme         [OPEN]
  → torus and semisimple-group recovery                 [OPEN]
  → smooth reductivity / schematic-closure equality     [OPEN]
```

The older `RootStringFiltrationData → X^p = 0` theorem remains independently
verified, but is not required by the new source-facing descent constructor.
The independent public entry point is `RequestProject.MoonenTensorCore`; it
does not pass through `RequestProject.Main` or alter `RequestProject.MinimalCore`.

## Independent Moonen derived-centre cone

```text
finite free character lattices + rational full rank
  → finite character cokernel                         [VERIFIED]
  → finite flat diagonalizable kernel                [STANDARD INTERFACE]
  + kernel = central intersection                    [STANDARD INTERFACE]
  → finite flat central intersection
  + reductive centre and derived closures
  → reductive central quotient                       [STANDARD INTERFACE]
  + proper and fibrewise closed canonical map        [STANDARD INTERFACES]
  → finite closed immersion
  + same generic image / closure minimality          [STANDARD INTERFACE]
  → Vasiu Lemma 3.1.6                                [CONDITIONAL ASSEMBLY]
```

Public root: `RequestProject.MoonenDerivedCentreCore`.  This cone is independent
of `RequestProject.MoonenTensorCore` and does not modify `MinimalCore`.

## Root matrix one-parameter cone

`RootSl2GenericFiberNilpotence` → `RootSl2DimensionBoundToTruncatedExponential` → `RootSl2ClosedOneParameter`

`TruncatedExponential` → `RootMatrixOneParameter` → `RootSl2ClosedOneParameter` → `MoonenRootSubgroupCore`

The cone is independent of `MinimalCore` and `MoonenDerivedCentreCore`.

## Separated-spectrum cone

```text
unit-separated finite weights + split polynomial annihilates H
  → polynomial Lagrange identities and split-polynomial divisibility [VERIFIED]
  → orthogonal idempotent projectors summing to one              [VERIFIED]
  → direct-sum spectral decomposition + scalar weight action     [VERIFIED]
```

Public root: `RequestProject.MoonenTorusWeightCore`.  Construction of the
source-specific Cartan operator, weights, and annihilating relation is external.

## Corrected AE.3 root-family boundary

```text
root-sl₂ bound → integral nilpotence → actual natural GL family
  + explicit polynomial pullback and representation compatibility [VERIFIED]
  + primitive coordinate → pullback surjective                     [VERIFIED]
  + universal determinant invertibility                            [VERIFIED]
  + affine coordinate-ring and determinant-open criteria           [EXACT INTERFACES]
  → closed immersion indexed by the actual family and pullback
```

## AE.3 elementary `p`-Lie-recoverable torus cone

```text
OneDimensionalTorusCharacters + SeparatedSpectrumProjectors
  + EndomorphismNilpotenceDescent
  → ElementaryPLieRecoverable
  → MoonenPLieRecoverableTorusCore
```

The cone derives pairwise units and the annihilating polynomial; neither is an
input field.  It is independent of `MoonenRootSubgroupCore`,
`MoonenDerivedCentreCore`, and `MinimalCore`.

## AE.3 root-string primitive-coordinate cone

```text
RootMatrixOneParameter + explicit integral adjacent root-string formulas
  → RootStringPrimitiveCoordinate
  → RootCoordinateData.of_rootStringBasis
```

## AE.3 finite `p`-Lie-recoverable torus cone

```text
ElementaryPLieRecoverable + CommutingPolynomialProjectors
  + FiniteOrthogonalIdempotents
  → PLieRecoverableTorus
  → MoonenPLieRecoverableTorusCore
```

The finite-family node derives generator and joint projectors, orthogonality, partition of unity, the joint decomposition, and full-character recovery.  Only the final exact faithful split-torus reconstruction theorem is an interface.

### AE.3 split-torus endpoint repair
The final represented-torus interface now uses the canonical recovered common
integral decomposition and the actual action character on every joint spectral
summand.  Character equality is derived generatorwise from Lie differentials;
faithful represented-torus equality remains relative only to the standard
split-torus reconstruction theorem.  No construction of Vasiu's actual
standard subtori or numerical-bound verification is claimed.

### Bounded additive matrix-family cone
`FactorialUnitBinomial` + `RootMatrixOneParameter`
→ `Verified/BoundedAdditiveMatrixFamily` (representations and universal law)
→ bivariate coefficient extraction → coefficient recursion
→ derived nilpotence → truncated-exponential natural-family equality
→ bounded uniqueness (verified).

The remaining exact edge is construction of the actual represented Chevalley
polynomial family and its numerical root-string degree bound.

### Represented Lie-action semantic repair (2026-08-02)
The final interface is now `RepresentedSplitTorusLieAction`: each represented torus has actual generator endomorphisms, and its action character is tied to those operators by their action on the common generic basis.  Theorems `actionCharacter_eq_of_lieAction_eq_H` and `recoveredActionCharacter_eq_of_lieAction_eq` recover character functions from equality of these actual operators; `pLieRecoverable_tori_equal_of_lie_equal` then gives equality of faithful represented split tori relative only to the standard faithful-character reconstruction field.  The recovered joint decomposition is unchanged.  Construction of Vasiu's standard subtori, numerical bounds, the range `s ≤ p ≤ 2s`, root-subgroup reconstruction, and SGA 3 assembly remain open.

## Bounded additive-family cone
`universal bivariate additive law` → `nested separated-variable coefficient` → `binomial convolution / above-bound vanishing` → `coefficient recursion` → `derived X^p=0` → `rootMatrixExp identification` → `bounded-family uniqueness`.

## Polynomially represented root-family cone
`actual RootMatrixOneParameterFamily + coordinate polynomials + degree < p +
linear coefficient` → `bounded coefficient reconstruction` → `universal
bivariate additivity derived at MvPolynomial variables` → `Prompt 1 natural
uniqueness` → `canonical rootMatrixOneParameter_natural`.

Open source edge: actual Chevalley root-string coordinate formulas and maximal
root-string-length bound.

## Integral Chevalley root-string cone
```text
actual normalized RootMatrixOneParameterFamily
+ finite integral based root strings
+ explicit divided-power entry formula
+ stringDimension ≤ s ≤ p
→ chevalleyCoordinatePolynomial
→ PolynomiallyRepresentedRootFamily
→ BoundedPolynomialRootFamilyData
→ canonical rootMatrixOneParameter_natural equality
+ unit terminal adjacent coefficient
→ RootCoordinateData
→ coordinate pullback surjective / closed immersion
→ MoonenChevalleyRootStringCore
```
The formula and unit coefficient are exact standard representation-theoretic
inputs; coordinate polynomials and bounded data are derived.

## AE.3 numerical-range cone (partial)
```text
finite standard SL₂ summands → s(H',M) maximum
stringDimension ≤ s ≤ p → coordinate degree < p
standard |weight difference| ≤ 2s + 2s < p → nondivisibility mod p
```
Actual standard-subtorus generation remains a source interface.  In the mixed
range, based-string positions are verified from actual `E/F` kernel filtrations;
the explicit multi-root intersections require only the indexed
`StandardRootSignatureDescentInterface` before represented-torus recovery.
`EasyRangeStandardSubtorusData + p>2s + standard weight bound`
→ derived `PLieRecoverableTorusData`
→ `ae3_torusRecovery_of_two_mul_s_lt_p`.

## AE.3 normalized-root cone
```text
common integral root matrices + actual Chevalley formula data
→ equal positive/negative normalized natural root families
→ equal represented root subgroup functors
```
The subsequent SGA 3 dense-big-cell implication is external and no public
group-equality theorem is present.

## Corrected AE.3 rescue boundaries
```text
supplied labelled strings → recovered positions inside each supplied label
actual equal generic actions → equal actual mixed-range action characters
common root matrices + supplied Chevalley formulas → equal root functors
square-zero inverse + mixed quadratic vanishing → unit conjugation linearization
projector split + kernel commutators in nextLayer → replacement modulo nextLayer
```
No arrow to mixed-range torus equality, reductive-group equality, or full
nilpotent-thickening alignment is currently public.  The SGA 3 same-big-cell
step remains the external boundary in `SGA3_BIG_CELL_EXACT_BOUNDARY.md`.

## Corrected AE.3 global chain (2026-08-03)
```text
projector Lie + odd standard sl2 + smooth/correct-dimensional AUTss
  -> actual central isogenies -> common maximal-torus Lie algebra
  -> easy/mixed numerical torus recovery -> normalized roots + big cells
  -> equality on geometric fibres -> equality over reduced overlap
  -> actual N^j End(M) congruence + projector intersection + smooth lift
  -> full overlap equality
  -> finite coordinate-algebra equalizer + exact affine-group effectivity input
  -> smoothness/reductivity descent + closure density inputs
  -> concrete corrected Claim 5.9.2 proposition
```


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

## Fixed-semantic good-cover dependency graph (2026-08-03)

```text
HodgeCoverTheory
  -> GoodHodgeCoverData T A
  -> ClassicalSourceRepresentationPackage T A
     -> selectClassicalCase U.dynkinType
        -> constructCommonClassicalCandidate
        -> constructANontrivialCandidate (actual PEL centralizer)
  -> candidate-indexed Hodge/representation/integral/central-extension theorems
  -> goodHodgeCover_simpleClassical (each leaf)
  -> ClassicalAdjointFactorization + iterated quasi-product interfaces
  -> goodHodgeCover_finiteProduct
  -> goodHodgeCover_classicalAdjoint
  -> preabelian_integralCanonicalModel_corrected_p_ge_5
     -> target normalization pro-etale/open-closed
     -> target smoothness
     -> target extension property
     -> target ICM recognition
```

Problem 5.9.4 has a separate dependency cone:
`SplitTorusCharacterKernel -> DerivedCentreReductivity -> MoonenDerivedCentreCore`.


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


## Public AE.3 schematic-closure layer (2026-08-10)

```text
Concrete/AffineGroupHopf.lean
  -> Concrete/HopfIdeal.lean            (HopfIdeal, quotient Hopf algebra,
                                         quotientCongrBialg, botQuotientBialgEquiv)
  -> Concrete/AffineClosedSubgroup.lean (ClosedSubgroup = HopfIdeal)
  -> Concrete/AffineGroupBaseChange.lean(genericFibre = G ×_R K)
  -> Concrete/GenericFibreLocalization.lean
     -> Open/FlatSchematicClosureTarget.lean
        GenericFibreSubgroupData -> contractedIdeal
                                 -> map_contractedIdeal_eq
                                 -> eq_contractedIdeal_of_flat
        ContractedClosureData / FlatClosureGroupData / ReductiveClosureTarget
        -> Conditional/AffineAmalgamatedGroup.lean
           AmalgamatedEmbeddingClosureData
             (ambient, descendedIdeal, descendedCoordEquiv : ≃ₐc,
              descendedFlat, genericIdeal, genericFibre_eq_original)
             -> amalgamatedGroup_eq_schematicClosure   (theorem)
             -> contractedClosure / flatClosure        (discharged layers)
             -> schematicClosureGroup / schematicClosureSubgroup
             -> descendedCoordEquivClosure             (≃ₐc)
           -> Conditional/VasiuAE3ActualSourceData.lean
              (AmbientGroup, genericIdeal, genericIdealRadicality,
               schematicClosureIdeal, map_schematicClosureIdeal)
              -> MoonenClaim592ActualSourceCore.lean
```

The regressions guarding this layer live in `RequestProject/Audit/GateTests.lean`
(retired field names, `BialgEquiv`-valued `descendedCoordEquiv`, and the
scope-accurate radicality hypothesis); the trivial-model certificate is
`RequestProject/Audit/TrivialAE3Model.lean`.

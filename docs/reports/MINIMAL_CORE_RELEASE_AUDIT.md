# Minimal core release audit

## Reproducibility

- Lean: `leanprover/lean4:v4.28.0`.
- Mathlib: `v4.28.0`, commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- Public entry point: `RequestProject.MinimalCore`.
- Exact built Lean-content commit: `d1d06f9b11dee3a70570570bd264935122a670ac`.

The clean audit removes `.lake/build`, rebuilds `RequestProject.MinimalCore`, and then rebuilds the full `RequestProject` target. The final tree is checked for untracked dependencies before release.

## Exported theorem inventory and statement audit

### Completed-local going-up

`VasiuICM.Conditional.sectioned_finite_twoGroup_completedCover_isEtale_actual` takes a raw completed 2-group stage system, per-adjacent-stage standard data, strict-henselian triviality, quadratic base data, `2` invertible, localization/tame/product packages, and terminal étaleness away from the uniformizer. Its proof body constructs the selected tower and derives relative faithfulness and adjacent alternatives; propagates étaleness away from the uniformizer; extracts the first bad stage and bottom quadratic generic fibre; derives horizontal parity; and applies the sectioned quadratic normalization contradiction.

The caller-supplied structures and load-bearing content are:

- `RawCompletedTwoGroupStageSystem`: raw stages, adjacent order-two actions/invariant identities, injective finite decompositions, sections, and normal selected factors;
- `RelativeAdjacentStandardData`: narrow standard relative adjacent algebra package;
- `StrictHenselianEtaleLocalTrivialityPackage`;
- `CompletedTowerQuadraticBaseData`: uniformizer, prime/uniformizer comparison, and sectioned quadratic base information;
- `LocalizationTameInvariantPackage`, `TameFiniteEtaleInvariantPackage`, `FiniteProductLocalizationPackage`, and `FiniteProductEtaleFactorPackage`;
- `hFinalRaw`: terminal raw stage is étale away from the uniformizer.

Thus the listed algebra interfaces and completed tower are fields/inputs; the adjacent alternatives, faithfulness, all-stage away-étaleness, first-bad-stage extraction, parity, and contradiction are performed in the theorem proof.

### Finite-level going-up

`VasiuICM.Conditional.gst_preabelian_finiteLevel_sourceDerived` additionally takes the finite Galois cover and global finite 2-group tower, source uniformizer/nonvanishing and oddness, finite presentation, formal-étale descent, `Open.GSTCanonicalLiftReductionsDense`, canonical-Witt-lift geometry at density-selected points, generic étaleness, and Zariski–Nagata purity. Density is not proved: `Open.GSTCanonicalLiftReductionsDense` is accurately classified as a Vasiu-specific source density input. `CanonicalWittLiftGeometry` stores primitive cover lifts, completed local base/decompositions/comparisons, and standard packages, but no étaleness conclusion. The theorem derives the completed raw tower and terminal comparison, local formal étaleness, Galois propagation, and special-fibre component argument, then invokes supplied purity.

### Forward degree-four tensor invariance

`targetLie_le_degreeFourTensorStabilizer_of_perfectForms` visibly takes `EndLieTraceKillingData R M`. Its fields are the target Lie subalgebra, freeness and finiteness, an equivalence realizing the restricted canonical trace pairing, its compatibility equation, an equivalence realizing the actual Killing form, and its compatibility equation. These are load-bearing perfect-form assumptions. From them the imported proof constructs the actual trace projector, Killing operator, and inverse-Killing operator, transports them to actual degree-four mixed tensors, and proves only forward target-Lie inclusion in their infinitesimal stabilizer. There is no reverse inclusion, reductivity, admissibility, or closure conclusion. The historical faithful-flat wrapper is deprecated as over-parameterized.

### Truncated exponential

`VasiuICM.truncatedExp_smul_mul_truncatedExp_smul` assumes only `[CommRing R]`, an `R`-module, explicit `IsUnit` factorial witnesses below `p`, and `X^p = 0`. The convolution separates lower total degrees from total degrees at least `p`; the latter vanish solely by `X^p = 0`. Coefficients are obtained from the explicit unit witnesses. No field, characteristic-zero, or `ℚ`-algebra instance occurs.

`rootOneParameter_zero`, `_add`, `_isUnit`, and `_inverse` package this as an endomorphism-valued function. The inverse theorem applies the additive law to `t + (-t)` and `(-t) + t`; it does not assume invertibility circularly. The wrapper does not claim `G_a` representability, a root subgroup scheme, or an affine-group-scheme morphism.

## Import and conditional-input inventory

The transitive project-local `Conditional/` or `Open/` files entering either going-up theorem are:

`ActualCompletedLocalTheorem`, `ActualEtaleAwayPropagation`, `BottomBaseTransport`, `CanonicalAdjacentQuotient`, `CanonicalCompletedAdjacentAction`, `CanonicalCompletedAdjacentSecondBaseChange`, `CanonicalCompletedStageEndpoints`, `CanonicalCompletedStageSections`, `CanonicalLocalizedAdjacentAction`, `CanonicalRawCompletedSystem`, `CanonicalStageDecomposition`, `CanonicalStageZeroInstances`, `CanonicalWittLiftGeometry`, `CompletedAdjacentAlternative`, `CompletedBaseChange`, `CompletedBranchComparison`, `CompletedFactorDichotomy`, `CompletedFirstBadStage`, `CompletedInvariantBaseChange`, `CompletedLocalBase`, `CompletedRawTerminalComparison`, `ComponentwiseKummerInput`, `DeconditionedCompletedTower`, `EtaleAwayBaseChange`, `ExcellentCompletedBaseChange`, `GSTFiniteLevel`, `GSTFiniteLevelFromWittDensity`, `GenuineEtaleProductFactor`, `GlobalCompletedTwoGroupTower`, `HenselianFactorSelection`, `HenselianFactorTransitivity`, `LocalizationBaseRestriction`, `LocalizedProductFactor`, `LocalizedTameInvariant`, `RawCompletedStageSystem`, `RelativeAdjacentBridge`, `RelativeSelectedEquivalence`, `SelectedFactorMaps`, `SimultaneousAdjacentBaseChange`, `SingletonHenselianDecomposition`, `SourceDerivedCompletedLocalTheorem`, `SourceDerivedHorizontalLocalization`, `StandardHenselianLocalAlgebra`, `TameFiniteEtaleInvariant`, `UnitTwoForward`, `WittLiftToCover`, `WittLiftToCoverAdapter`, `ZariskiNagataPurity`, and `Open/GSTOrdinaryDensity`.

Directory labels were not used to classify theorem strength. The concrete theorem types and proof bodies govern the classifications above. In particular, the `Open/GSTOrdinaryDensity` dependency contributes the explicit caller hypothesis `Open.GSTCanonicalLiftReductionsDense`.

## Axiom inventory

For each requested declaration, `#print axioms` reports exactly:

`[propext, Classical.choice, Quot.sound]`.

This applies to the completed-local theorem, finite-level theorem, preferred tensor theorem, truncated scalar law, `rootOneParameter_add`, and `rootOneParameter_inverse`. No custom axiom is reported.

## Kernel judgments

| kernel | verdict |
|---|---|
| completed local Kummer/finite-2-group going-up (and explicitly conditional finite-level corollary) | **Pass** — exact statement, derived steps, and external packages are separated |
| forward projector/Killing degree-four tensor invariance | **Pass** — perfect forms remain visible assumptions and only forward inclusion is exported |
| truncated-exponential one-parameter law | **Pass** — ring-general, explicit factorial units and nilpotence, with non-circular inverse |

## Outside the core

Outside this release are full Proposition `prop:lie-recovery`, Moonen's tensor-stabilizer/reductivity concern, root and torus subgroup schemes, root-`sl₂` nilpotence, Chevalley lattices and torus weights, semisimple generation, smooth reductivity and schematic-closure equality, Hodge deformation/formal smoothness, good Hodge covers, and the full preabelian integral-model theorem.

## Final verdict

**Minimal core verified and wrapped.**

## Final verification record

The clean build was run at content commit
`00ce9c7c90b95f56cf250104c897b342d4b44579`; after the sole subsequent Lean
change corrected a namespace in a module docstring, the full build was rerun
successfully at `d1d06f9b11dee3a70570570bd264935122a670ac`.  The clean audit commands were:

```text
rm -rf .lake/build
lake build RequestProject.MinimalCore
lake build
```

Results:

```text
Build completed successfully (8152 jobs).  # RequestProject.MinimalCore
Build completed successfully (8222 jobs).  # full RequestProject target
```

`git status --short` was empty after the clean builds, so no untracked or
modified local file was needed.  The final Lean-content commit
`d1d06f9b11dee3a70570570bd264935122a670ac` also built successfully (8222 jobs).  A source scan of the minimal cone found no
`sorry`, `admit`, custom `axiom`, `unsafe`, or `implemented_by`.  The axiom
commands and full theorem types were independently elaborated from an audit
file importing only `RequestProject.MinimalCore`; all commands succeeded.

# Persistent task state

Updated: 2026-08-24

> **How to read this file.**  It is append-only.  The authoritative record is
> the **last** "Invocation checkpoint" section at the end of the file; the
> "Current state" summary immediately below is a digest of it, refreshed
> whenever a checkpoint is appended.  Everything under "Completed work" and the
> earlier checkpoints is history, kept for the failed-approach record.

## Current state (2026-08-24, working tree after finite-projective Ext-class base change)

**Repository health.**  `sorry`-free, no custom `axiom`.  The generic
Messing/UVE modules, the actual Hodge Method I cone, R3 regression, and both
existing UVE guards pass targeted checking.

**What closed recently (R3 / Messing).**

* `MessingVectorExtension.proj_smooth` proves that every Messing torsor
  projection is smooth by the product calculation after self-pullback and
  fppf descent.
* `lieOfExtensionExact` proves the full intrinsic Lie short exact sequence for
  every Messing extension over a local affine base.
* `intrinsicDualLieSequence_of_abelianUVE` now derives both Lie exactness and
  projectivity of the abelian Lie algebra; neither is a caller premise.
* The generic Lie-base-change and derived `D_Messing` base-change theorems no
  longer request smoothness of the Messing projection.  The production Hodge
  cone and its regression expose all of these unconditional results.
* `MessingVectorExtension.baseChange` now constructs the actual scalar-extended
  fppf-exact sequence, and the final UVE comparison is derived from the sharper
  assertion that this extension remains universal.
* On the actual finite-projective relative-`H¹` route, the base-changed kernel
  is identified with `V(R' ⊗_R N)`, the scalar-extended extension is packaged
  by that concrete kernel, and equality with the target identity Ext-class now
  proves universality, target UVE existence, and the final UVE comparison.
* Scalar extension is now a proved well-defined map on the actual quotient
  `ExtVecClassLF`; it preserves extension isomorphisms including the concrete
  kernel identification.  Coherent naturality specializes to the identity
  class, and `ActualHodgeMethodI` now derives `D_Messing` base change without
  caller-supplied target UVE existence or a caller-supplied UVE comparison.

**The live frontier.**  R2A remains shortest-path and globally highest
leverage, but its quotient-indexed descended group and Hodge integral model
are independent in the present exact data: the Hodge carrier has no integral
closed immersion into the AE.3 lattice ambient and no coordinate-index
identification.  Its comparison is therefore a genuine source theorem.  The
independent R3 frontier is now the genuine Mazur--Messing/EGA source package:
relative-`H¹` classifications over the two bases, `f_*O_A = O_S` (which gives
`Hom(A,V)=0`), and the coherent naturality square for scalar extension.
The scalar-extension map, its identity specialization, preservation of
universality, target existence, the UVE comparison, and production
`D_Messing` base change are proved consequences.

**Genuinely external, not work items.**  Deligne/Shimura semantics, good
embedding, Weil-restriction construction, pro-etale cover class, scheme
normalization, integral canonical model, Va3 Lemma 6.2.3, and Messing's
Ext/base-change theorem for the universal vector extension.

**Repository hygiene (2026-08-24).**  175 root-level duplicate and stale
report files were deleted; `docs/reports/` is the single canonical copy and
`docs/` holds the roadmap, source ledger and layout map.  The 18 files left at
the root are the live directives (`CONTINUE_UNTIL_DONE.md`,
`MATH_FIRST_DIRECTIVE.md`), this ledger, `PROJECT_STATUS.md`, `README.md`, and
the unique AE.3 implementation reports that other tracked files cite by name.

## Completed work

- The checked quotient-indexed AE.3 descent cone constructs component Hopf
  closures from root-big-cell certificates and produces the two-chart descended
  affine group (`AE3RepresentedRootCoverQuotientDescent.lean`).
- Full SGA3 big-cell data can now be packaged as actual `FullBigCellEvidence`
  rather than as a caller-selected overlap proposition
  (`AE3RepresentedOverlapRecovery.lean`).
- The base-change cone contains scalar-extension comparisons for
  split tori, additive groups, inversion, binary multiplication, and nested
  three-factor multiplication (`SplitTorusBaseChange.lean`,
  `SplitReductiveBaseChange.lean`).
- The repeated-torus output map now has an explicit tensor-generator formula
  and an explicit scalar-extension compatibility proof
  (`duplicateTorusFactor_baseChange`), committed in `a343bbe`.
- Split-reductive weight naturality under base change is now explicit:
  `baseChange_rootWeightMap`, `baseChange_torusConjugationMap`, and
  `baseChange_root_weight` transport the root-weight equality through the
  split-torus/additive comparison maps; `isReductive_baseChange_of_generated`
  leaves only the generation clause as input.
- Actual typed AE.3 case evidence now exposes its direct Hopf-ideal,
  coordinate-bialgebra, and algebra-valued-point consequences via
  `AE3ActualTypedCaseEvidence.overlapIdealEquality`,
  `AE3ActualTypedCaseEvidence.coordBialgEquiv`, and
  `AE3ActualTypedCaseEvidence.pointsEquality`.
- The actual-source coordinate-overlap theorem now has case-evidence adapters
  `overlapSymm_of_caseEvidence`,
  `overlapSymm_of_caseEvidence_left`, and
  `overlapSymm_of_caseEvidence_right`; `vasiuAE3FiniteAffineAmalgamDiagram`
  uses these instead of restating raw overlap group equality at the diagram
  construction site.
- Represented reduced/full overlap recovery now has named
  `ReducedBigCellIdentifications` and `FullBigCellIdentifications` packages,
  plus `ofIdentifications` constructors, so normalized root data, constructed
  SGA3 big cells, constructed pullback identifications, and common torus
  comparison travel as one source-shaped datum instead of loose equalities.
- Root-cover quotient descent now has
  `descendedAffineGroupOfRootCoverFamilyIdentifications`, which accepts
  normalized full-overlap root data, the represented SGA3 big cell, and
  `FullBigCellIdentifications` directly, constructing the `FullBigCellEvidence`
  internally before descending the affine group.
- The represented `n`-chart quotient family diagram now has
  `QuotientIndexedFamilyDiagram.ofRootCoverFamilyIdentifications`, which
  assembles pairwise `FullBigCellEvidence` from families of normalized root
  data, SGA3 big cells, and named constructed-pullback/common-torus
  identifications.
- The honest two-chart quotient diagram now also has
  `QuotientIndexedTwoChartDiagram.ofRootCoverFamilyIdentifications`, aligning
  the two-chart and `n`-chart APIs around the same source-shaped full-overlap
  boundary.
- Represented global IND input now has
  `toINDTwoComponentDataOfIdentifications` and
  `representedIND_overlapEquality_ofIdentifications`, so the global corrected
  AE.3 input path can also start from normalized root data, a represented
  SGA3 big cell, and named constructed-pullback/common-torus identifications.
- The focused contracted-quotient/overlap audit gate now guards the
  source-shaped represented global API, requiring `FullBigCellIdentifications`,
  `FullBigCellEvidence.ofIdentifications`, and the identification-based IND
  input/equality declarations.
- The focused represented `n`-chart descent gate now guards
  `QuotientIndexedFamilyDiagram.ofRootCoverFamilyIdentifications`, including
  its normalized-root/SGA3/`FullBigCellIdentifications` input surface and its
  internal construction of pairwise `FullBigCellEvidence`.
- The focused P2 quotient/tensor/integral gate now also guards
  `QuotientIndexedTwoChartDiagram.ofRootCoverFamilyIdentifications`, requiring
  the two-chart source-shaped API to expose normalized roots, SGA3 big cells,
  and `FullBigCellIdentifications`, and to construct `FullBigCellEvidence`
  before using the existing root-cover family descent.
- The focused contracted-quotient/overlap audit gate now additionally guards
  `descendedAffineGroupOfRootCoverFamilyIdentifications`, so the direct
  root-cover descent edge is pinned to the same source-shaped normalized-root,
  SGA3 big-cell, and `FullBigCellIdentifications` boundary.
- A new focused split-reductive base-change gate guards the repaired weight
  naturality edge: `baseChange_torusConjugationMap` must use
  `baseChange_multiplyThreeMaps`, the triple tensor comparison, and
  `duplicateTorusFactor_baseChange`, while `baseChange_root_weight` and
  `isReductive_baseChange_of_generated` must discharge weight through the
  transported root-weight theorem.
- Split-reductive base change now has a sharper generation frontier:
  `SplitReductiveClosedSubgroupBaseChangeDescent` records actual contraction
  of arbitrary closed subgroups of `G_S` back to `G`, and
  `baseChange_generated_of_closedSubgroupDescent` proves this descent plus
  canonical coordinate injectivity for the split torus and additive group
  suffices to ascend the original generation clause.  The wrapper
  `isReductive_baseChange_of_closedSubgroupDescent` reduces reductivity to this
  Hopf-ideal descent boundary.
- `AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat` now proves
  canonical coordinate injectivity from
  `Module.FaithfullyFlat.tensorProduct_mk_injective`; consequently
  `isReductive_baseChange_of_closedSubgroupDescent_faithfullyFlat` reduces the
  split-reductive base-change frontier to faithful flatness plus actual
  closed-subgroup extension/contraction.
- The remaining split-reductive descent boundary has been pushed down one
  level: `HopfIdeal.BaseChangeDescent` records extension/contraction for
  arbitrary Hopf ideals of `S ⊗[k] O(G)`, its adapter builds the closed-subgroup
  descent package, and
  `isReductive_baseChange_of_hopfIdealDescent_faithfullyFlat` reduces the
  split-reductive base-change theorem to faithful flatness plus this
  Hopf-ideal boundary.
- Represented global corrected AE.3 input now also exposes the source-ordered
  reduced-overlap path:
  `toINDTwoComponentDataOfReduced`,
  `toINDTwoComponentDataOfReducedIdentifications`,
  `representedIND_overlapEquality_ofReduced`, and
  `representedIND_overlapEquality_ofReducedIdentifications` construct the
  global two-component input from represented reduced SGA 3 big-cell evidence
  plus the named nilpotent-thickening theorem, rather than requiring a
  full-overlap big-cell package first.
- The quotient-indexed two-chart coordinate layer now also has the
  source-ordered reduced-overlap coordinate frontier:
  `quotientRestrictRightOfReduced_surjective` proves the right restriction
  built from represented reduced big-cell evidence plus nilpotent thickening
  is a surjective quotient-base-change map, and
  `QuotientCompatibleCoordinatesOfReduced` constructs the compatible
  coordinate subring without requiring nonreduced `FullBigCellEvidence`.
- The source-ordered reduced-overlap route has been promoted to a genuine
  two-chart quotient diagram surface:
  `QuotientIndexedTwoChartReducedDiagram` stores represented reduced
  big-cell evidence and the named nilpotent-thickening theorem, supplies the
  actual chart groups, overlap group, left/right restrictions, coordinate
  equalizer, scalar map, chart evaluations, and base equalizer, and
  `reducedTwoChartDiagramOfRootCoverFamilyIdentifications` connects this
  surface directly to root-cover data.
- The reduced two-chart diagram now reaches the native tensor-descent
  interface: in `AE3RepresentedQuotientTensorDescent.lean`, the reduced
  namespace defines its chart bases, chart coordinate algebras, chart base
  maps, semilinear chart evaluations, chart comultiplications,
  `TensorEffectivity`, native chart comparison maps, and the descended
  comultiplication produced by tensor effectivity.
- The reduced two-chart diagram now has the first Hopf compatibility layer:
  `QuotientIndexedTwoChartReducedDiagram.RestrictionCounitCompatibility` and
  `RestrictionAntipodeCompatibility` state preservation of counit and antipode
  by the actual reduced-path left/right restrictions, and
  `restrictionCounitCompatibility` /
  `restrictionAntipodeCompatibility` prove these from the constructed
  left restriction and the source-ordered reduced right restriction.
- The reduced two-chart Hopf layer now descends the remaining native Hopf
  operations from source-ordered reduced overlap data:
  `CounitOverlapCompatibility` and
  `AntipodeOverlapCompatibility` are derived from the constructed restriction
  compatibilities; `descendedCounitAlgHom` and `descendedAntipode` are defined
  on the reduced coordinate equalizer; and
  `descended_mul_antipode_rTensor_comul_apply` /
  `descended_mul_antipode_lTensor_comul_apply` prove the two antipode identities
  from reduced `TensorEffectivity` and the native chart Hopf laws.
- The reduced affine-group assembly path now has the counit side of the
  bialgebra laws: in `AE3RepresentedQuotientAffineGroup.lean`, the reduced
  namespace proves semilinearity of chart evaluation, compatibility of chart
  evaluation with counit contraction in both tensor factors, the two reduced
  counit identities `descendedComul_rTensor_counit` and
  `descendedComul_lTensor_counit`, and their algebra-homomorphism forms
  `descendedComul_counit_left` and `descendedComul_counit_right`.
- The reduced right-triple/coassociativity layer is now proved in
  `AE3RepresentedQuotientHopf.lean`: the reduced namespace defines
  `rightTripleEvaluation`, `nativeRightTripleComparisonAdd`, proves the tensor
  generator formulas and bijectivity propagation, proves joint injectivity
  from two-ideal flatness, proves the `lTensor`/associated `rTensor` evaluation
  formulas, and proves `descendedComul_coassoc` plus
  `rightTensorCube_flat`.  `AE3RepresentedQuotientAffineGroup.lean` now uses
  this to construct the reduced `descendedBialgebra` and
  `descendedHopfAlgebra` under the remaining explicit chart-comparison
  injectivity boundary.
- The reduced two-chart diagram now has the global-base chart coordinate
  instances needed by represented Milnor patching:
  `QuotientIndexedTwoChartReducedDiagram.leftCoordRAlgebra`,
  `rightCoordRAlgebra`, `overlapCoordRAlgebra`, and the three scalar-tower
  compatibilities live in `AE3QuotientChartInstances.lean`.
- The reduced finite-type boundary is discharged in
  `AE3RepresentedQuotientFiniteType.lean`: the reduced namespace now has
  `restrictLeftOverR`, `restrictRightOverR`,
  `coordinateEqualizerEquivFiniteTypePullback`,
  `coordinateEqualizer_finiteType`, and
  `coordinateEqualizer_isNoetherianRing`, using the source-ordered reduced
  right restriction and `quotientRestrictRightOfReduced_surjective`.
- The reduced native chart-comparison boundary is discharged in
  `AE3RepresentedQuotientPatching.lean`: the reduced namespace now proves the
  actual left/right restriction algebra maps, their overlap base-change
  bijectivity, the two kernel computations, left/right evaluation
  surjectivity, and
  `QuotientIndexedTwoChartReducedDiagram.nativeCoordinateComparisons_bijective`.
- The reduced affine-group surface now packages the proved reduced Hopf and
  finite-type mathematics:
  `QuotientIndexedTwoChartReducedDiagram.descendedAffineGroup` constructs an
  `AffineGroupHopf R` from `[Module.Flat R D.coordinateEqualizer]` and a
  reduced `TensorEffectivity` hypothesis.  Its counit and antipode overlap
  compatibilities are proved internally, and the coassociativity triple
  injectivity is derived from the newly proved reduced native coordinate
  comparisons via `nativeRightTripleComparisonAdd_bijective`.
- Reduced tensor effectivity from flatness is now discharged end-to-end:
  `AE3RepresentedQuotientTensorDescent.lean` defines the reduced native tensor
  comparison, its generator formula, bijectivity propagation, reduced
  `ComultiplicationInRange`, and `tensorEffectivity_of_flat_comparisons`;
  `AE3RepresentedQuotientComulRange.lean` proves the reduced overlap/tensor
  comparison layer, reduced `restrictedLocalComul_eq`,
  `comultiplicationInRange_of_flat_nativeComparisons`, and
  `tensorEffectivity_of_flat_nativeComparisons`; and
  `AE3RepresentedQuotientHopfEffectivity.lean` integrates this with reduced
  Milnor patching as `QuotientIndexedTwoChartReducedDiagram.tensorEffectivity_of_flat`.
- The reduced affine-group constructor is now specialized to the flat case:
  `QuotientIndexedTwoChartReducedDiagram.descendedAffineGroupOfFlat` constructs
  an `AffineGroupHopf R` from only `[Module.Flat R D.coordinateEqualizer]`,
  using the reduced source-ordered overlap path and without requiring
  nonreduced `FullBigCellEvidence` or a caller-supplied `TensorEffectivity`.
- The reduced coordinate equalizer flatness boundary is discharged on the
  source-ordered reduced-overlap path:
  `QuotientIndexedTwoChartReducedDiagram.chartIdeal_inf_eq_bot`,
  `quotientBaseChange_flat_left`, `quotientBaseChange_flat_right`,
  `coordinateEqualizer_flat_of_chartFlat`,
  `coordinateEqualizer_flat_of_componentClosureFlat`, and
  `coordinateEqualizer_flat_of_componentClosureSmooth` reproduce the Milnor
  flat-patching argument using the reduced native chart comparisons and the
  reduced right restriction, rather than passing through nonreduced
  `FullBigCellEvidence`.
- Root-cover quotient descent now has a reduced affine-group endpoint:
  `descendedAffineGroupOfReducedRootCoverFamilyIdentifications` starts from
  the common source certificate, root-cover component covers, represented
  reduced SGA 3 big-cell data, `ReducedBigCellIdentifications`, and the named
  nilpotent-thickening theorem; it constructs the reduced two-chart diagram,
  proves flatness of its coordinate equalizer from root-cover smoothness, and
  applies `QuotientIndexedTwoChartReducedDiagram.descendedAffineGroupOfFlat`.
- The reduced affine-group constructor now exposes its coordinate algebra
  definitionally and has chart-operation restriction theorems:
  `QuotientIndexedTwoChartReducedDiagram.descendedAffineGroupOfFlat_coord`,
  `descendedAffineGroupOfFlat_comulAlgHom_apply`,
  `descendedAffineGroupOfFlat_counitAlgHom_apply`,
  `descendedAffineGroupOfFlat_antipode_apply`,
  `tensorEvaluation_descendedAffineGroupOfFlat_comul`,
  `chartBaseMap_descendedAffineGroupOfFlat_counit`, and
  `chartEvaluation_descendedAffineGroupOfFlat_antipode`.  These pin the
  reduced root-cover affine group back to the component chart Hopf operations
  without needing nonreduced overlap evidence.
- The reduced affine-group effectivity package is now source-correct for
  quotient bases:
  `QuotientIndexedTwoChartReducedDiagram.QuotientIndexedAffineGroupDescentEffectivity`
  carries the proved flatness of the reduced coordinate equalizer internally
  and records chartwise compatibility of comultiplication, counit, and antipode
  with the actual quotient-base component Hopf operations.  Its constructor
  `quotientIndexedAffineGroupDescentEffectivityOfFlat` is built from the
  proved reduced Hopf descent and Milnor flatness, not from caller-selected
  compatibility propositions.
- Root-cover quotient descent now exposes this reduced quotient-indexed
  effectivity directly:
  `quotientIndexedAffineGroupDescentEffectivityOfReducedRootCoverFamilyIdentifications`
  consumes the common source certificate, root-cover component covers,
  represented reduced SGA 3 big-cell data, `ReducedBigCellIdentifications`,
  and the nilpotent-thickening theorem; it constructs the reduced two-chart
  diagram, proves coordinate-equalizer flatness from root-cover smoothness,
  and returns the chart-operation effectivity package over the actual
  quotient bases.
- The corrected global AE.3 consumer now has a downstream quotient-indexed
  reduced lane in `AE3QuotientIndexedGlobalAmalgamation.lean`:
  `CorrectedAE3Global.QuotientIndexedReduced.chartAffineGroup` keeps chart
  groups over the actual quotient bases, `QuotientIndexedCoverDescentTheorems`
  separates local reductivity predicates over `R/I_left` and `R/I_right` from
  the global predicate over `R`, and
  `vasiu_corrected_AE3_reductive_closure_quotientIndexed` /
  `moonen_claim_5_9_2_corrected_quotientIndexed` consume the checked
  quotient-indexed effectivity package directly.
- The root-cover reduced path is now connected to the quotient-indexed global
  endpoint in `AE3RootCoverQuotientIndexedGlobal.lean`:
  `vasiu_corrected_AE3_reductive_closure_of_reducedRootCover` starts from the
  source certificate, root-cover component covers, represented reduced SGA 3
  big-cell data, `ReducedBigCellIdentifications`, and nilpotent thickening;
  it constructs the quotient-indexed reduced effectivity internally and then
  applies the quotient-indexed Vasiu global endpoint.  The effectivity package
  is no longer a caller hypothesis on this route.
- The quotient-indexed global smoothness boundary has been narrowed to actual
  coordinate smoothness.  In `AE3RepresentedQuotientAffineGroup.lean`, the
  reduced namespace now proves
  `descendedAffineGroupOfFlat_isSmooth` and
  `QuotientIndexedAffineGroupDescentEffectivity.descendedAffineGroup_isSmooth`,
  so `E.DescendedAffineGroup.IsSmooth` follows from
  `Algebra.Smooth R D.coordinateEqualizer`.  The same namespace now also has
  reduced root-big-cell principal-cover constructors/theorems
  `descendedAffineGroupOfRootBigCellPrincipalCover`,
  `descendedAffineGroupOfRootBigCellPrincipalCoverOfFiniteType`,
  `descendedAffineGroup_isSmooth_of_rootBigCellPrincipalCover`, and
  `descendedAffineGroup_isSmooth_of_rootBigCellPrincipalCoverOfFiniteType`.
  `QuotientIndexedCoverDescentTheorems` in
  `AE3QuotientIndexedGlobalAmalgamation.lean` therefore carries
  `coordinateSmooth : Algebra.Smooth R D.coordinateEqualizer` instead of a
  conclusion-shaped smoothness descent function, and the global/root-cover
  endpoints print only `[propext, Classical.choice, Quot.sound]`.
- The reduced quotient patching layer now has the actual principal-open
  smooth-cover gluing machinery needed for the reduced equalizer.  In
  `AE3RepresentedQuotientPatching.lean`, the reduced namespace now defines and
  proves:
  `liftLeftCoordinate`, `liftRightCoordinate`,
  `evaluateLeft_liftLeftCoordinate`, `evaluateRight_liftRightCoordinate`,
  `evaluateLeftAlgHom`, `evaluateRightAlgHom`,
  `localizedEvaluateLeft_surjective`,
  `localizedEvaluateRight_surjective`,
  `localizedEvaluateLeft_bijective_of_kernelPower`,
  `localizedEvaluateRight_bijective_of_kernelPower`,
  `liftedChartCoverElement`,
  `liftedChartCoverElement_span_eq_top`,
  `liftedRootBigCellCoverElements_span_eq_top`,
  `coordinateMapOfCompatibleCharts`,
  `rootCoordinateMapOfCompatibleChartCovers`,
  `rootBigCellPrincipalCoverOfLiftedChartCovers`,
  `coordinateMap_surjective_of_lifted_localizations`,
  `rootBigCellPrincipalCoverOfKernelPower`,
  `rootBigCellPrincipalCoverOfLocalizedSurjectiveOfKernelPower`, and
  `rootBigCellPrincipalCoverOfCompatibleChartRootMaps`.  Thus the
  unit-ideal/covering part of smoothness for `D.coordinateEqualizer` is proved
  on the source-ordered reduced path; the remaining field is the localized
  bijectivity/kernel-power recovery of the reduced root-coordinate map on
  those lifted principal opens.
- The reduced root-coordinate map now exposes its exact chart composites and
  has a kernel-power version of the final compatible-chart smooth-cover
  constructor.  In `AE3RepresentedQuotientPatching.lean`,
  `rootCoordinateMapOfCompatibleChartCovers_eq_left` and
  `rootCoordinateMapOfCompatibleChartCovers_eq_right` identify the global
  reduced root-coordinate map with the left/right chart root-coordinate
  composites.  The new
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfKernelPower` constructs
  the actual `RootBigCellPrincipalCover D.coordinateEqualizer ...` from the
  compatible chart root maps once localized surjectivity and the precise
  kernel-power annihilation statement are proved for those lifted principal
  opens.
- Hopf-ideal base change now commutes with sums:
  `HopfIdeal.baseChange_sup` proves
  `(HopfIdeal.sup I J).baseChange S =
  HopfIdeal.sup (I.baseChange S) (J.baseChange S)`.  This is the
  scheme-theoretic-intersection compatibility needed by later component and
  overlap arguments, and the targeted checks
  `lake env lean RequestProject/Concrete/AffineGroupBaseChange.lean` and
  `lake build RequestProject.Concrete.SplitReductiveBaseChange` pass.

## Current objective

Advance the next dependency-closed Target-M mathematical edge: construct or
source the actual root-big-cell/principal-open smooth cover for the reduced
coordinate equalizer `D.coordinateEqualizer`.  The unit-ideal cover and the
source-shaped reduced root-coordinate map are now constructed, and the map is
identified with its left/right chart composites.  Localized surjectivity on
the lifted principal opens is now proved under the source-shaped localized
comparison equivalences.  The global root-coordinate kernel-power statement
has been reduced through evaluation kernels, component-ideal torsion, and the
zero intersection of the two component ideals to one sharp source theorem:
each opposite evaluated lifted chart element must lie in the opposite
component ideal-generated submodule of the opposite chart coordinate ring.
Then discharge the remaining quotient-indexed reductivity descent and
strict-henselian reductivity descent boundaries.

## Latest autonomous progress

- Added the localization-comparison transport lemma
  `awayMap_three_comp_surjective_of_localizedAlgEquiv_of_eq` in
  `RequestProject/Concrete/TwoIdealAlgebraPatching.lean`.  It proves the
  three-stage principal-localization surjectivity theorem when the final
  localized comparison equivalence is supplied at an intermediate element
  `b` known equal to `g (f a)`.  This is the exact coercion/equality transport
  needed by chart-to-global root-coordinate maps.
- Proved
  `QuotientIndexedTwoChartReducedDiagram.rootCoordinateMapOfCompatibleChartCovers_localizedSurjective`
  in `RequestProject/Conditional/AE3RepresentedQuotientPatching.lean`.
  The theorem derives localized surjectivity of the reduced global
  root-coordinate map on each lifted left/right chart principal open from:
  chart evaluation localized surjectivity, the chart
  `RootBigCellPrincipalCover` localized bijectivity, and localized comparison
  equivalences from the chart root-built domains to the common global
  root-built domain.  The proof uses
  `rootCoordinateMapOfCompatibleChartCovers_eq_left/right` to identify the
  global map with the corresponding chart composite.
- Proved
  `QuotientIndexedTwoChartReducedDiagram.rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation`.
  This removes the global root-coordinate `kernelPower` obligation by deriving
  it from the sharper left/right evaluation-kernel power statements.  The
  proof uses localized comparison injectivity, chart root-coordinate
  localized injectivity, the left/right root-coordinate composite identities,
  and one final evaluation-kernel power application.
- Added
  `QuotientIndexedTwoChartReducedDiagram.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfEvaluationKernelPower`,
  which assembles the reduced equalizer root-big-cell principal cover from
  chart covers, localized comparison equivalences, and left/right evaluation
  kernel-power statements, without separately asking for localized
  surjectivity or global root-coordinate kernel-power.
- Added the algebra lemma `pow_torsion_of_mem_ideal_smul_top` in
  `RequestProject/Concrete/TwoIdealAlgebraPatching.lean`: if a principal
  element power-kills every scalar from an ideal `I`, then it power-kills
  every element of `I • ⊤`.
- Proved
  `QuotientIndexedTwoChartReducedDiagram.evaluateLeft_kernelPower_of_componentIdeal_pow_torsion`
  and
  `evaluateRight_kernelPower_of_componentIdeal_pow_torsion`, using the
  existing kernel computations `ker_evaluateLeftData` and
  `ker_evaluateRightData`.
- Added
  `QuotientIndexedTwoChartReducedDiagram.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsion`.
  This is now the sharpest smooth-cover constructor: it assembles the reduced
  equalizer root-big-cell principal cover from chart covers, localized
  comparison equivalences, and component-ideal scalar pow-torsion on the
  lifted chart opens.
- Added the pure algebra lemma
  `ideal_smul_mul_scalar_eq_zero_of_inf_eq_bot`: if two scalar ideals have
  zero intersection, then any element of `J • ⊤` annihilates every scalar from
  `I`.  The proof is by `Submodule.smul_induction_on` and the product
  containment `I * J ≤ I ⊓ J`.
- Proved the reduced opposite-coordinate reductions
  `leftOppositeCoordinatePowTorsion_of_rightCoordinate_mem_rightIdeal` and
  `rightOppositeCoordinatePowTorsion_of_leftCoordinate_mem_leftIdeal`.
  These show that, for a lifted left chart element, membership of its right
  coordinate in `I.ideal D.right • ⊤` gives the required annihilation of
  scalars from `I.ideal D.left` with exponent `1`, and symmetrically on the
  other side.
- Added
  `QuotientIndexedTwoChartReducedDiagram.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinateIdealMem`.
  This is now the sharpest checked smooth-cover constructor: it assembles the
  reduced equalizer root-big-cell principal cover from chart covers, localized
  comparison equivalences, and opposite-coordinate ideal-membership of the
  lifted chart cover elements.
- Proved the zero-opposite lift route in
  `AE3RepresentedQuotientPatching.lean`.  New definitions
  `liftLeftCoordinateWithRightZero` and
  `liftRightCoordinateWithLeftZero` construct explicit equalizer lifts
  `(b, 0)` and `(0, b)` when the corresponding chart element has zero overlap
  restriction.  Their evaluation lemmas are definitional, and
  `evaluateLeft_kernelPower_of_liftLeftCoordinateWithRightZero` /
  `evaluateRight_kernelPower_of_liftRightCoordinateWithLeftZero` prove the
  relevant evaluation-kernel power statements with exponent `1`.
- Generalized the unit-ideal and local-to-global algebra for this route:
  `liftedChartCoverElement_span_eq_top_of_lifts` proves the upstairs span
  result for arbitrary chosen lifts with the correct chart evaluations,
  `liftedChartCoverElementWithOppositeZero` packages zero-opposite lifts,
  `liftedChartCoverElementWithOppositeZero_span_eq_top` proves their
  unit-ideal cover property, and
  `coordinateMap_surjective_of_lifted_localizations_of_lifts` derives global
  coordinate-map surjectivity from principal-local surjectivity on any such
  lift family.
- Verified with:
  `lake env lean RequestProject/Concrete/TwoIdealAlgebraPatching.lean`,
  `lake build RequestProject.Concrete.TwoIdealAlgebraPatching`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientPatching.lean`,
  and
  `lake build RequestProject.Conditional.AE3RepresentedQuotientPatching`.

## Exact next action

1. Do not try to prove arbitrary Hopf-ideal/closed-subgroup descent from
   faithful flatness alone.  Faithful flatness gives extension-contraction for
   ideals that are already extended, but not existence of an extension for an
   arbitrary ideal of `S ⊗[k] O(G)`; the honest existence theorem needs descent
   datum/effectivity or a source-specific generation argument.
2. Exact current theorem/frontier:
   `CorrectedAE3Global.QuotientIndexedReduced.QuotientIndexedCoverDescentTheorems`.
   Its smoothness field is now the concrete statement
   `Algebra.Smooth R D.coordinateEqualizer`, not a descent function.  The
   missing smoothness source input is therefore an actual
   `H0PrimeRootBigCell.RootBigCellPrincipalCover D.coordinateEqualizer ...`
   (or an equivalent proof of `Algebra.Smooth R D.coordinateEqualizer`) for
   the reduced quotient-indexed equalizer.  Its remaining descent content is
   reductivity: local reductivity over the quotient bases
   `componentBase I.ideal D.left/right` must imply the standard global
   reductivity predicate for `E.DescendedAffineGroup`.
3. Do not coerce component chart groups into global `R`-affine groups unless
   an actual scalar-restriction theorem for quotient-base affine groups is
   formalized.  The available completed route is quotient-indexed effectivity.
4. Failed approach worth remembering: directly rewriting
   `E.DescendedAffineGroup.Coord = D.coordinateEqualizer` inside
   `Algebra.Smooth R E.DescendedAffineGroup.Coord` fails because the motive
   depends on the coordinate ring's `CommRing` instance.  Destruct `E`,
   install its stored `flat` field locally, and use
   `descendedAffineGroupOfFlat_isSmooth` definitionally.
5. Closest next Lean action: finish adapting the root-coordinate localized
   surjectivity/kernel-power constructors from the old canonical `surjInv`
   lift family to arbitrary chosen lifts, then specialize them to the
   zero-opposite lift family.  The zero-opposite path needs source overlap
   vanishing hypotheses
   `D.restrictLeftAlgHom ... (cover₁.coverElement i) = 0` and
   `D.restrictRightAlgHom ... (cover₂.coverElement i) = 0`; under these,
   the explicit lifts `(cover₁.coverElement i, 0)` and
   `(0, cover₂.coverElement i)` already have the correct evaluations,
   generate the unit ideal upstairs, and satisfy evaluation-kernel power with
   exponent `1`.  The remaining technical work is to generalize
   `rootCoordinateMapOfCompatibleChartCovers_localizedSurjective`,
   `rootCoordinateMapOfCompatibleChartCovers_kernelPower_of_evaluation`, and
   the final `RootBigCellPrincipalCover` constructors so their principal
   elements are `Sum.elim leftLift rightLift` rather than
   `liftedChartCoverElement`.
   After that, prove or source the actual overlap-vanishing theorem for the
   chosen chart root-big-cell cover elements.
6. After that, attack reductivity descent in the same quotient-indexed
   shape, keeping separate local predicates over chart bases and the global
   predicate over `R`.
7. Continue replacing any remaining consumers of raw overlap group equality
   with source-typed consequences where they need Hopf ideals, coordinate
   equivalences, pointwise equalities, or quotient restriction maps.
8. Extend nearby represented/root-cover consumers that can follow the
   source-ordered reduced-overlap plus nilpotent-thickening path, instead of
   prematurely requiring full nonreduced big-cell evidence.
9. Resume the represented `FullBigCellEvidence` construction problem where
   full nonreduced data is genuinely required: normalized overlap roots,
   common torus data, and identifications with the constructed pullbacks.
10. Prefer normalized root/common-torus comparisons that connect existing
   constructed pullbacks, rather than adding caller-selected propositions.
11. Run targeted builds after public-surface changes; avoid full semantic gates
   until an actual Target-M milestone requires them.

## Unresolved blockers

- Arbitrary closed-subgroup generation after base change is now reduced to
  Hopf-ideal extension/contraction
  (`HopfIdeal.BaseChangeDescent`) for scalar extension; under faithful flatness,
  coordinate injectivity is already proved.  The weight condition no longer
  requires an external hypothesis.  Important failed approach: attempting to
  construct `HopfIdeal.BaseChangeDescent` by canonical contraction along
  `O(G) → S ⊗[k] O(G)` is mathematically insufficient for arbitrary ideals;
  faithful flatness alone does not imply every ideal of the tensor product is
  extended from the base.
- Producing `FullBigCellEvidence` from corrected AE.3 branches still requires
  normalized overlap roots, common torus data, and identifications with the
  constructed pullbacks.  These must remain source-typed inputs until built.
  For the global `IND` input, the reduced-overlap route can now be used when a
  named nilpotent-thickening theorem is available.  Failed approach worth
  remembering: do not try to manufacture `FullBigCellEvidence` from reduced
  evidence plus thickening; `FullBigCellEvidence` contains actual nonreduced
  normalized root data and a nonreduced represented SGA3 big cell, while the
  reduced route should instead feed quotient restrictions/equalizers directly.
- Failed approach worth remembering: after adding a new declaration to
  an upstream file, `lake env lean` on a downstream file can see a stale
  `.olean` and report the new constant as unknown.  This happened again for
  the reduced patching and finite-type theorems before checking
  `AE3RepresentedQuotientAffineGroup.lean`; building
  `RequestProject.Conditional.AE3RepresentedQuotientPatching` and
  `RequestProject.Conditional.AE3RepresentedQuotientFiniteType` once fixed the
  downstream visibility.  Build the changed module once before checking
  downstream consumers.
- Failed tooling approach worth remembering: the reduced right-triple
  coassociativity block in `AE3RepresentedQuotientHopf.lean` times out under
  default heartbeat limits.  The file now uses the same higher
  `maxHeartbeats`, `synthInstance.maxHeartbeats`, and `maxRecDepth` settings as
  the full Hopf-law file.
- Failed approach worth remembering: trying to state reduced chart pullbacks
  immediately as `AffineGroupHopf.Hom` runs into a real base mismatch.  The
  component chart groups are affine groups over `R/I_i`, while
  `AffineGroupHopf.Hom` is homogeneous in the base ring.  First formalize
  either scalar restriction of quotient-base affine groups to `R` or a
  quotient-indexed effectivity package with local groups over their actual
  quotient bases.  The quotient-indexed effectivity package is now the checked
  route; use it for the next global consumer.
- Failed approach worth remembering: putting `[Module.Flat R
  D.coordinateEqualizer]` as a typeclass parameter of
  `QuotientIndexedAffineGroupDescentEffectivity` made the root-cover-level
  return type demand a flatness instance before the constructor body could
  prove it.  The fixed form stores `flat : Module.Flat R D.coordinateEqualizer`
  as a field and installs it locally for the descended affine group and
  compatibility fields.
- Failed approach worth remembering: importing
  `AE3RepresentedQuotientAffineGroup` directly into
  `AE3GlobalAmalgamation.lean` creates a transitive self-import/duplicate
  declaration cycle.  Keep the quotient-indexed global consumer in the
  downstream file `AE3QuotientIndexedGlobalAmalgamation.lean`, which imports
  both the legacy global layer and the reduced quotient affine group layer.
- Closed comparison/root-coordinate part of the smoothness cover:
  localized surjectivity and global root-coordinate kernel-power now follow
  from source-shaped localized comparison equivalences plus component-ideal
  scalar pow-torsion.  The remaining smoothness-cover theorem is this
  component-ideal pow-torsion statement.
- Failed approach worth remembering: mapping an opposite coordinate product
  to zero on the overlap only gives membership in a restriction kernel; by
  itself this is not zero in the opposite chart coordinate ring.  The useful
  reduction is sharper: first prove the opposite evaluated lift itself lies in
  the opposite component ideal-generated submodule, then use
  `ideal_smul_mul_scalar_eq_zero_of_inf_eq_bot` and
  `I.selected_inf_eq_bot` to get scalar annihilation with exponent `1`.
- Failed approach worth remembering: the canonical
  `liftLeftCoordinate`/`liftRightCoordinate` are `surjInv` choices.  Even when
  a chart cover element has zero overlap restriction, `surjInv` need not be
  the zero-opposite lift `(b, 0)` or `(0, b)`.  Directly asking for the
  canonical lift's opposite coordinate to lie in the opposite component ideal
  is therefore too strong.  Use the explicit zero-opposite lifts and
  arbitrary-lift cover lemmas instead.
- Failed approach worth remembering: `restrictRight c = 0` in the right chart
  gives `c ∈ I.ideal D.left • ⊤` by `ker_restrictRightAlgHom`, not
  `c ∈ I.ideal D.right • ⊤`; this does not annihilate scalars from
  `I.ideal D.left`.  The zero-opposite lift avoids this wrong-ideal route.
- Mathematical progress in the latest cycle:
  `AE3RepresentedQuotientPatching.lean` now has arbitrary-lift versions of the
  reduced root-coordinate localized-surjectivity and kernel-power reductions,
  plus arbitrary-lift principal-cover constructors.  The checked endpoint is
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfZeroOppositeLifts`:
  if the selected left chart cover elements restrict to zero on the overlap,
  and symmetrically on the right, then the explicit `(b, 0)` and `(0, b)`
  equalizer lifts discharge the evaluation-kernel-power hypotheses and produce
  the global reduced root-big-cell principal cover.
- Mathematical progress in the latest cycle:
  formalized the obstruction to using zero-opposite lifts for an ordinary
  nonzero overlap.  `RootBigCellPrincipalCover
  .codomain_subsingleton_of_coverElement_maps_zero` proves that if every
  principal element of a unit-ideal cover maps to zero under a ring
  homomorphism, then the target ring is subsingleton.  The reduced quotient
  specializations
  `overlapCoord_subsingleton_of_left_coverElement_restrict_zero` and
  `overlapCoord_subsingleton_of_right_coverElement_restrict_zero` show that
  the hoped-for hypotheses
  `D.restrictLeftAlgHom ... (cover₁.coverElement i) = 0` for all `i`, or the
  right-hand analogue, collapse `D.overlapGroup.Coord`.  Thus the previous
  "prove all component cover elements vanish on the overlap" route is
  mathematically false for the nonzero AE.3 overlap.
- Mathematical progress in the latest cycle:
  removed the canonical-`surjInv` dependency from the viable component-ideal
  torsion route.  New lemmas
  `evaluateLeft_kernelPower_of_componentIdeal_pow_torsion_of_lift` and
  `evaluateRight_kernelPower_of_componentIdeal_pow_torsion_of_lift` show that
  any chosen equalizer lift whose powers annihilate scalars from the relevant
  component ideal kills the corresponding evaluation kernel.  The new
  constructor
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsionLifts`
  feeds arbitrary source-chosen lifts into the already proved arbitrary-lift
  localized-surjectivity and kernel-power machinery.  Thus the remaining
  smoothness source input no longer has to mention the canonical `surjInv`
  lifts.
- Mathematical progress in the latest cycle:
  sharpened the chosen-lift frontier by proving the same-component quotient
  ideal acts trivially on its own chart coordinate algebra.  The general
  algebra lemma
  `ideal_smul_top_eq_bot_of_algebraMap_eq_zero` now lives in
  `TwoIdealAlgebraPatching.lean`; its reduced quotient specializations
  `leftComponentIdeal_smul_top_leftCoord_eq_bot` and
  `rightComponentIdeal_smul_top_rightCoord_eq_bot` live in
  `AE3RepresentedQuotientPatching.lean`.  Consequently
  `leftOppositeCoordinateIdealMem_lift_iff_zero` and
  `rightOppositeCoordinateIdealMem_lift_iff_zero` show that the previously
  exposed opposite-coordinate ideal-membership shortcut is exactly a
  zero-opposite-coordinate condition, not a weaker source theorem.
- Mathematical progress in the latest cycle:
  reduced the component-ideal scalar pow-torsion frontier to a source-natural
  nilpotence statement for chosen opposite coordinates.  New lemmas
  `leftOppositeCoordinatePowTorsion_of_rightCoordinate_nilpotent_lift`,
  `rightOppositeCoordinatePowTorsion_of_leftCoordinate_nilpotent_lift`,
  `leftComponentIdeal_pow_torsion_of_rightCoordinate_nilpotent_lift`, and
  `rightComponentIdeal_pow_torsion_of_leftCoordinate_nilpotent_lift` prove
  that nilpotence of the opposite coordinate of a chosen equalizer lift
  supplies the required scalar pow-torsion.  The constructor
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfNilpotentOppositeLifts`
  now feeds nilpotent chosen opposite coordinates directly into the global
  reduced root-big-cell principal cover.
- Mathematical progress in the latest cycle:
  checked the primary source around Va3 4.3.6 and formalized the algebraic
  bridge needed to pull nilpotence back from the overlap.  The source gives
  nilpotence for the nilradical `N` of `R/(I_left+I_right)` and conjugacy data
  congruent to the identity modulo `N`; this is nilpotence on the overlap
  thickening, not automatically in a component chart coordinate algebra.  The
  new theorem
  `isNilpotent_of_map_isNilpotent_of_kernel_nilpotent` proves that chart
  nilpotence follows from overlap nilpotence exactly when every element of
  the restriction kernel is nilpotent.  Its reduced quotient specializations
  are
  `rightCoordinate_nilpotent_of_restrictRight_nilpotent_of_kernel_nilpotent`
  and
  `leftCoordinate_nilpotent_of_restrictLeft_nilpotent_of_kernel_nilpotent`.
- Mathematical progress in the latest cycle:
  proved the standard sufficient condition for nilpotent restriction kernels.
  `isNilpotent_of_mem_ideal_smul_top_of_ideal_pow_eq_bot` shows that if a
  scalar ideal has a zero power, every element of the submodule it generates
  in a commutative algebra is nilpotent.  The reduced quotient specializations
  `rightRestriction_kernel_nilpotent_of_leftIdeal_pow_eq_bot` and
  `leftRestriction_kernel_nilpotent_of_rightIdeal_pow_eq_bot` combine this
  with the existing kernel computations
  `ker_restrictRightAlgHom` and `ker_restrictLeftAlgHom`.  Thus the
  chart-nilpotence route is now reduced to actual nilpotence of the component
  ideals acting through the opposite chart, a condition not supplied by the
  current AE.3 two-component hypotheses.
- The new quotient-indexed global lane still has honest external mathematical
  boundaries, but the smoothness boundary is now concrete:
  the principal-open family and source-shaped coordinate map are now
  constructed, with left/right composite comparison lemmas.  The feasible
  smoothness frontier is not all-element overlap vanishing or same-component
  ideal membership; it is to discharge component-ideal scalar pow-torsion for
  source-chosen equalizer lifts.  A sharper sufficient input is now nilpotence
  of the chosen opposite coordinates, exposed by
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfComponentIdealPowTorsionLifts`,
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinatePowTorsionLifts`,
  and
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfNilpotentOppositeLifts`.
  Once this source nilpotence/pow-torsion theorem is connected,
  `Algebra.Smooth R D.coordinateEqualizer` can be filled by `cover.smooth`.
  The remaining global boundary is quotient-indexed reductivity descent,
  followed by strict-henselian reductivity descent from the constructed global
  group over `R` to the actual closure over `R0`.
- The direct nilpotent-opposite-coordinate route has been source-checked
  against Va3 4.3.6: Vasiu supplies nilpotence of the nilradical `N` of the
  overlap ring `R/(I_1+I_2)` and then uses SGA3 conjugacy/amalgamated-sum
  uniqueness; the source does not supply nilpotence of component ideals in
  `R` or scalar pow-torsion of chart principal elements.  Therefore the
  previous chart-nilpotence sufficient condition is too strong for the
  source path.
- The reduced global smoothness boundary now has a proved principal-cover
  integration theorem in `AE3RepresentedQuotientHopfEffectivity.lean`:
  `coordinateEqualizer_smooth_of_principalSmoothCover` derives
  `Algebra.Smooth R D.coordinateEqualizer` from an actual
  `H0PrimeRootBigCell.PrincipalSmoothCover R D.coordinateEqualizer`, using
  the already proved reduced finite-type theorem and noetherian finite
  presentation; `coordinateEqualizer_smooth_of_rootBigCellPrincipalCover`
  specializes this to a `RootBigCellPrincipalCover`.  Thus the remaining
  smoothness theorem is no longer a bare smoothness field: it is the actual
  construction of such a principal smooth cover from the SGA3/Milnor
  amalgamation argument.
- The concrete Milnor localization prerequisite has been sharpened in
  `TwoIdealAlgebraPatching.lean`.  New theorems
  `localizedLeftProjection_bijective_of_kernelPower` and
  `localizedRightProjection_bijective_of_kernelPower` prove that a projection
  from a two-algebra pullback becomes an isomorphism after inverting a chosen
  principal element once that element power-annihilates the projection kernel.
  The smooth forms
  `smooth_away_leftProjection_of_kernelPower` and
  `smooth_away_rightProjection_of_kernelPower` transfer smoothness of the
  localized chart across this isomorphism.  This is a genuine reusable
  Milnor-local statement, but by itself it does not solve AE.3 smoothness
  because the component chart localizations are smooth over the quotient bases
  `R/I_i`, not automatically smooth over `R`.
- The principal smooth-cover frontier is now expressed in the more concrete
  local-chart form.  `H0PrimeRootBigCell.PrincipalSmoothCover.ofLocalizedEquiv`
  constructs a principal smooth cover from principal elements spanning the
  unit ideal plus actual localized algebra equivalences
  `Localization.Away (element i) ≃ₐ[R] ChartCoord i` to smooth `R`-algebras.
  The reduced equalizer specialization
  `coordinateEqualizer_smooth_of_localizedEquivCover` in
  `AE3RepresentedQuotientHopfEffectivity.lean` proves
  `Algebra.Smooth R D.coordinateEqualizer` directly from such a family.  This
  replaces the remaining smoothness field by explicit local smooth chart
  data over the global base `R`.
- The quotient-indexed global endpoint no longer stores a bare
  `coordinateSmooth : Algebra.Smooth R D.coordinateEqualizer` in
  `QuotientIndexedCoverDescentTheorems`.  It now stores
  `ReducedEqualizerLocalizedSmoothCover`, whose fields are actual principal
  elements, unit-ideal cover proof, smooth global-base chart algebras, and
  localized algebra equivalences.  Its theorem `coordinateSmooth` derives the
  previous smoothness conclusion by applying
  `D.coordinateEqualizer_smooth_of_localizedEquivCover`.
- The root-built chart route is connected to the new global surface:
  `ReducedEqualizerLocalizedSmoothCover.ofRootBigCellPrincipalCover` converts a
  `H0PrimeRootBigCell.RootBigCellPrincipalCover D.coordinateEqualizer rootData bigCell`
  into the localized smooth-cover record by taking each chart algebra to be
  the corresponding principal localization of the represented big-cell domain
  and using the cover's bijective localized big-cell maps as the required
  equivalences.
- The compatible component-chart root-map route is now connected all the way
  to the global smooth-cover field.  In
  `AE3QuotientIndexedGlobalAmalgamation.lean`,
  `ReducedEqualizerLocalizedSmoothCover.ofCompatibleChartRootMapsOfEvaluationKernelPower`
  consumes a global root datum over `R`, component root data over the actual
  quotient bases, root-built component covers, comparison maps to the global
  big-cell domain, localized comparison equivalences, and the two
  evaluation-kernel power-annihilation hypotheses; it constructs the
  `ReducedEqualizerLocalizedSmoothCover` needed by
  `QuotientIndexedCoverDescentTheorems.smoothCover`.  This composes the
  previously proved Milnor/root-cover constructor
  `D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfEvaluationKernelPower`
  with `ofRootBigCellPrincipalCover`, so the global endpoint no longer needs
  smoothness or principal-cover data as a separate assumption once these
  source chart inputs are supplied.
- The quotient-indexed global theorem package itself can now be constructed
  from the same source chart data:
  `QuotientIndexedCoverDescentTheorems.ofCompatibleChartRootMapsOfEvaluationKernelPower`
  fills the `smoothCover` field using the compatible-chart constructor and
  leaves only the local/global reductivity predicates, the local reductivity
  proofs, and the effective quotient reductivity descent theorem as reductive
  inputs.  This removes the need to supply an already-built smooth cover when
  the actual SGA3/Vasiu global root chart and comparison data are available.
- The quotient-indexed global smoothness frontier has been sharpened one more
  step in `AE3QuotientIndexedGlobalAmalgamation.lean`.  New constructors
  `GlobalRootChartComparisonData.smoothCoverOfOppositeCoordinateIdealMem` and
  `QuotientIndexedCoverDescentTheorems.ofGlobalRootChartComparisonDataOfOppositeCoordinateIdealMem`
  connect the already-proved reduced Milnor patching theorem
  `rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinateIdealMem`
  to the global theorem package.  Thus the global package no longer has to ask
  for raw left/right evaluation-kernel power hypotheses: these are derived from
  the sharper source-shaped statement that the opposite coordinate of each
  canonical lifted chart element lies in the opposite component-ideal generated
  submodule.
- Verified this change with
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`
  and the downstream targeted build
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Mathematical progress in the latest invocation:
  `SGA3RepresentedBigCell.lean` now proves the canonical same-base
  factorwise coordinate construction for represented big-cell domains.
  `SGA3RepresentedBigCellData.representedBigCellDomainMap` combines actual
  coordinate maps on the negative-root parameter group, torus, and
  positive-root parameter group into a coordinate map on
  `U^- × T × U^+`, and
  `representedBigCellDomainMap_tmul` records the pure-tensor formula
  `(u, t, v) ↦ (negativeMap u, torusMap t, positiveMap v)`.  This removes the
  tensor-product construction itself from the global chart-comparison
  boundary.
- Diagnosed the next obstruction precisely: the quotient-indexed AE.3
  comparison is cross-base, from component big-cell domains over `R/I_left`
  and `R/I_right` to a global big-cell domain over `R`.  The same-base tensor
  construction applies only after the source theorem supplies the quotient-base
  algebra structure/compatibility on the global target, i.e. after proving that
  the relevant component ideal maps to zero in the global root-domain
  coordinate algebra.  This is exactly the base-compatibility content recorded
  by the `hbase₁` and `hbase₂` fields of `GlobalRootChartComparisonData`;
  it is not a consequence of generic split-torus/additive base-change alone.
- Verified this invocation with
  `lake env lean RequestProject/Conditional/SGA3RepresentedBigCell.lean` and
  `lake build RequestProject.Conditional.SGA3RepresentedBigCell RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Mathematical progress in the latest invocation:
  `QuotientBaseGeometry.lean` now proves the exact quotient-algebra bridge
  needed for the cross-base root-chart comparison.  The new
  `quotientAlgebraOfIdealMapEqZero` turns a ring map `R → A` that kills an
  ideal `J` into an actual `Algebra (R ⧸ J) A`; the theorem
  `algebraMap_quotientAlgebraOfIdealMapEqZero_mk` records that its algebra map
  sends the quotient class of `r` to the original image of `r`.  The component
  specializations
  `componentBaseAlgebraOfIdealMapEqZero` and
  `algebraMap_componentBaseAlgebraOfIdealMapEqZero_componentQuotient` do the
  same for Vasiu's component bases `R/I_i`.
- This removes a genuine prerequisite from the global root-chart frontier:
  once the source construction proves that `I_left` or `I_right` acts
  trivially on the chosen global root-domain coordinate target, Lean now has
  the actual quotient-base algebra structure needed to state factor maps over
  `R/I_left` or `R/I_right`, instead of using a bare ring map with an informal
  base-compatibility side condition.
- Verified this invocation with
  `lake env lean RequestProject/Conditional/QuotientBaseGeometry.lean` and
  `lake build RequestProject.Conditional.QuotientBaseGeometry RequestProject.Conditional.SGA3RepresentedBigCell RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.

## Exact next mathematical action

Do not pursue all-element overlap vanishing for component covers; it collapses
the overlap coordinate ring.  Do not pursue same-component ideal membership
for opposite coordinates either; it has been proved equivalent to
zero-opposite-coordinate membership in the quotient chart.  Also do not keep
trying the nilpotent-opposite-coordinate route unless a new source theorem is
found: Va3 4.3.6 supplies overlap nilradical nilpotence, not nilpotence of
component ideals or scalar pow-torsion of component principal elements.

The exact next mathematical action is now to supply the actual SGA3/Vasiu
global root-chart comparison data required by
`QuotientIndexedCoverDescentTheorems.ofGlobalRootChartComparisonDataOfOppositeCoordinateIdealMem`.
This means a global root datum and represented big cell over `R`, comparison
maps from the left and right component big-cell domains to that global
big-cell domain, proofs that those maps respect the `R`-base maps, the common
composite compatibility through the reduced equalizer evaluations, and the
localized comparison equivalences.  After that, the only remaining smoothness
inputs are the two opposite-coordinate ideal-membership statements for the
canonical lifted chart elements; the evaluation-kernel power statements are
now proved internally from those memberships.

Latest progress: `SGA3RepresentedBigCellData` now has
`representedBigCellDomainMapToAlgebra` and the tensor-generator formula
`representedBigCellDomainMapToAlgebra_tmul`.  This proves the actual
tensor-product construction needed for a cross-base big-cell comparison into an
arbitrary target algebra: once a component ideal is proved to act trivially on
the global big-cell coordinate algebra, the induced quotient-base algebra
structure can be used with source-supplied negative-root, torus, and
positive-root factor maps to build the whole
`U^- × T × U^+` coordinate map.  This is a real prerequisite for filling the
`compare₁`/`compare₂` fields of `GlobalRootChartComparisonData`; it does not
itself assert the missing SGA3/Vasiu comparison theorem.

Do not substitute the reduced-overlap root datum for the global root datum:
the constructors now make the base mismatch explicit.  The reduced-overlap
root data proves overlap equality; the smooth cover of the global equalizer
requires a root-built chart over `R` and comparison maps from the component
charts.  Projection localization of `TwoIdealAlgebraPatching.Pullback` remains
available under explicit kernel-power hypotheses, but it applies only after
the global-base chart map/comparison data have been identified.

The closest prerequisite to attack next is a source-shaped construction or
boundary for the cross-base global root-chart comparison data itself: do not
repackage it as smoothness.  It should expose actual
`AE3NormalizedRootRecoveryData ... R`, `SGA3RepresentedBigCellData`, factorwise
root-parameter and torus comparison maps if available, the induced whole-domain
comparison maps via `representedBigCellDomainMapToAlgebra` once the target has
the needed quotient-base algebra structures, base compatibility
(`hbase₁`/`hbase₂`), common-composite compatibility, and localized comparison
equivalences.  Exact current theorem/frontier: prove, from the SGA3/Vasiu
global root-chart comparison, that each relevant component ideal acts
trivially on the corresponding global big-cell coordinate target; instantiate
`componentBaseAlgebraOfIdealMapEqZero`; then provide the component
negative-root, torus, and positive-root factor maps as algebra maps over
`R/I_left` and `R/I_right`, assemble `compare₁`/`compare₂` with
`representedBigCellDomainMapToAlgebra`, and prove `hbase₁`/`hbase₂`.
Failed approaches worth remembering: the reduced-overlap datum cannot replace
the global root datum, all-element overlap vanishing collapses the overlap
coordinate ring, same-component opposite-coordinate membership is equivalent
to a zero-opposite-coordinate statement, and Va3 §4.3.6 supplies overlap
nilradical nilpotence rather than component-ideal nilpotence or power torsion.
Exact next mathematical action: formalize/source the component-ideal
triviality and factorwise cross-base root/tori comparison maps into the global
big-cell coordinate algebra, then assemble the two `GlobalRootChartComparisonData`
comparison maps with the new constructor.

Latest progress: the attempted component-ideal-triviality route has now been
checked against the Lean statement of `GlobalRootChartComparisonData` and
proved to be a real obstruction.  The new theorems
`GlobalRootChartComparisonData.left_ideal_scalar_eq_zero` and
`GlobalRootChartComparisonData.right_ideal_scalar_eq_zero` show that the
current `hbase₁`/`hbase₂` requirements force every scalar in `I_left` and
`I_right` respectively to act as zero on the alleged global represented
big-cell coordinate algebra over `R`.  Thus a comparison map from a component
chart over `R/I_i` into an honest global `R`-big-cell domain is not merely
missing a factor-map construction: for nonzero component ideals it requires
the global target to have quotient-base scalar action.  This is not what
Vasiu §4.3.6 does; the source proves equality on the overlap and then uses
IND/amalgamated sums to obtain the global reductive group.

Current theorem/frontier after this diagnosis: do not continue trying to
construct `GlobalRootChartComparisonData` with target
`(representedBigCellDomain root bigCell.Torus).Coord` over `R` unless the
component ideals are known to act trivially on that target.  The source-correct
next mathematical action is to formalize the Va3 §4.3.6 final step after
overlap equality: from the two component reductive closures over `R/I_left`
and `R/I_right`, their equality over `R/(I_left+I_right)`, connected fibres,
splitness over the strictly henselian component bases, and the SGA3
uniqueness theorem, construct/prove the reductivity of the amalgamated global
group over `R` and identify it with the closure in `GL(M)`.  In the current
Lean surface this means replacing the impossible global-root-chart comparison
frontier by the effective quotient reductivity descent theorem currently
stored as
`QuotientIndexedCoverDescentTheorems.reductive_of_effective_quotient_descent`,
or a source-shaped structure immediately below it that names the actual
IND/amalgamated-sum hypotheses.

Failed approach worth remembering: the sentence “prove component ideals act
trivially on the global root-domain target” is not a normal missing lemma for
the source situation.  The Lean consequence above shows it is exactly the
collapse condition induced by using the wrong target for cross-base chart
comparison.

Latest progress: the generic quotient-indexed reductivity descent implication
now has a source-shaped replacement boundary.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`,
`INDAmalgamatedReductivityData` records the actual Va3 §4.3.6 final-step
ingredients in order: local reductivity of the two component closures,
connected fibres of the amalgamated group, splitness over the strictly
henselian component bases, the SGA3 uniqueness identification of the
amalgamated split reductive model, and the componentwise closed-embedding
identification with the closure in `GL(M)`.  Its theorem
`INDAmalgamatedReductivityData.globalReductive` extracts the global
reductivity conclusion only after those named hypotheses are supplied.  The
constructor `QuotientIndexedCoverDescentTheorems.ofINDAmalgamatedReductivityData`
then builds the global theorem package from explicit smooth-cover data plus
this IND/amalgamated datum, instead of requiring a bare
`reductive_of_effective_quotient_descent` function from the caller.

Exact current theorem/frontier: prove the source theorem represented by
`INDAmalgamatedReductivityData.reductive_of_IND_amalgamatedSum` from the
preceding fields, replacing the remaining Prop-shaped placeholders with actual
definitions as they become available.  The shortest next mathematical action
is to define the first missing standard predicate in this chain, namely
connected fibres for a represented affine group over the relevant component
bases, and then prove/record the source implication that connected component
fibres plus overlap equality give connected fibres of the descended
amalgamated group.  After that, formalize splitness over strictly henselian
component bases and the SGA3 uniqueness step.

## Relevant files and tests

- `RequestProject/Concrete/SplitReductiveBaseChange.lean`
- `RequestProject/Concrete/SplitTorusBaseChange.lean`
- `RequestProject/Concrete/AffineGroupBaseChange.lean`
- `RequestProject/Conditional/AE3RepresentedOverlapRecovery.lean`
- `RequestProject/Conditional/AE3RepresentedRootCoverQuotientDescent.lean`
- `RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`
- `RequestProject/Conditional/AE3RootCoverQuotientIndexedGlobal.lean`
- `docs/reports/WEIGHTED_ROADMAP_TRAVERSAL.md`
- Targeted commands: `lake build RequestProject.Concrete.SplitReductiveBaseChange`
  and `lake build RequestProject.Conditional.AE3RepresentedRootCoverQuotientDescent`.
- Newly checked commands:
  `lake env lean RequestProject/Conditional/AE3H0PrimeRootBigCellSmoothness.lean`,
  `lake build RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness`,
  `lake env lean RequestProject/Concrete/SplitReductiveBaseChange.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientAmalgam.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientRestrictions.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedRootCoverQuotientDescent.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientTensorDescent.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientHopf.lean`,
  `lake env lean RequestProject/Conditional/AE3QuotientChartInstances.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientFiniteType.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientPatching.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientTensorDescent.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientComulRange.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientHopfEffectivity.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientAffineGroup.lean`,
  `lake env lean RequestProject/Conditional/AE3QuotientEqualizerFlatness.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedRootCoverQuotientDescent.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientAffineGroup.lean`,
  `lake env lean RequestProject/Conditional/AE3RepresentedRootCoverQuotientDescent.lean`,
  `lake env lean RequestProject/Conditional/AE3GlobalAmalgamation.lean`,
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`,
  `lake env lean RequestProject/Conditional/AE3RootCoverQuotientIndexedGlobal.lean`,
  `lake build RequestProject.Conditional.AE3QuotientChartInstances`,
  `lake env lean RequestProject/Concrete/TwoIdealAlgebraPatching.lean`,
  `lake build RequestProject.Concrete.TwoIdealAlgebraPatching`,
  `lake env lean RequestProject/Concrete/TwoIdealAlgebraPatching.lean`,
  `lake build RequestProject.Concrete.TwoIdealAlgebraPatching`,
  `lake env lean RequestProject/Concrete/TwoIdealAlgebraPatching.lean`,
  `lake build RequestProject.Concrete.TwoIdealAlgebraPatching`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientTensorDescent`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientComulRange`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientPatching`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientFiniteType`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientHopfEffectivity`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientAmalgam`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientRestrictions`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientTensorDescent`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientHopf`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientAffineGroup`,
  `lake build RequestProject.Conditional.AE3QuotientEqualizerFlatness`,
  `lake build RequestProject.Conditional.AE3RepresentedRootCoverQuotientDescent`,
  `lake build RequestProject.Conditional.AE3RepresentedQuotientAffineGroup`,
  `lake build RequestProject.Conditional.AE3RepresentedRootCoverQuotientDescent`,
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation`,
  `lake build RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`,
  `lake build RequestProject.Conditional.AE3RepresentedGlobalInput`,
  `lake build RequestProject.Audit.AE3ContractedQuotientOverlapGate`, and
  `bash scripts/run_semantic_gates.sh`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientHopfEffectivity.lean`
  and
  `lake build RequestProject.Conditional.AE3RepresentedQuotientHopfEffectivity`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Concrete/TwoIdealAlgebraPatching.lean` and
  `lake build RequestProject.Concrete.TwoIdealAlgebraPatching`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3H0PrimeRootBigCellSmoothness.lean`,
  `lake build RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness`,
  `lake env lean RequestProject/Conditional/AE3RepresentedQuotientHopfEffectivity.lean`,
  and
  `lake build RequestProject.Conditional.AE3RepresentedQuotientHopfEffectivity`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`,
  `lake env lean RequestProject/Conditional/AE3RootCoverQuotientIndexedGlobal.lean`,
  and
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`,
  `lake env lean RequestProject/Conditional/AE3RootCoverQuotientIndexedGlobal.lean`,
  and
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`,
  `lake env lean RequestProject/Conditional/AE3RootCoverQuotientIndexedGlobal.lean`,
  and
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/SGA3RepresentedBigCell.lean` and
  `lake build RequestProject.Conditional.SGA3RepresentedBigCell RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`
  and
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Newly checked in the latest invocation:
  `lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`
  and
  `lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.
- Semantic gate command: `bash scripts/run_semantic_gates.sh`.

Latest progress: replaced the first remaining Prop-shaped IND/amalgamated
placeholder with actual represented-affine-group fibre mathematics.  In
`AffineGroupProperties.lean`, `AffineGroupHopf.IsConnected` is now the
connectedness of `PrimeSpectrum G.Coord`, and
`AffineGroupHopf.HasConnectedFibres` is the connectedness of the actual affine
fibre coordinate spectrum `PrimeSpectrum (K ⊗[R] G.Coord)` for every
field-valued scalar extension `R → K`.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`,
`INDAmalgamatedReductivityData.componentFibresConnected` is no longer a free
`Prop`: it is the pair
`D.leftGroup.HasConnectedFibres ∧ D.rightGroup.HasConnectedFibres`.  The source
step after overlap equality is now isolated as the typed theorem field
`descendedFibresConnected_of_componentFibres`, producing
`E.DescendedAffineGroup.HasConnectedFibres`; SGA3 uniqueness and the final
closed-embedding/reductivity step now consume that actual descended-fibre
predicate.

Exact current theorem/frontier: prove
`descendedFibresConnected_of_componentFibres` from the quotient-indexed overlap
equality/amalgamated equalizer construction, i.e. formalize the Va3 §4.3.6
sentence that, after
`${H^\prime_1}_{R_{12}}={H^\prime_2}_{R_{12}}$`, connected component fibres
imply connected fibres of the amalgamated descended group.  The closest
missing prerequisite is a PrimeSpectrum-level statement that the fibre of the
coordinate equalizer over a field is covered by/identified with the glued
component fibres along the common overlap, preserving connectedness.

Failed approaches worth remembering: a first downstream Lean run failed only
because `AE3QuotientIndexedGlobalAmalgamation.lean` did not import
`AffineGroupProperties`; after adding the direct import and rebuilding the
dependency, the same file checked.  No mathematical obstruction arose in
stating the affine fibre predicate.  The older global root-chart target
remains the wrong route unless component ideals act trivially on the global
big-cell target.

Exact next mathematical action: define the fibre-level equalizer/gluing map
for `E.DescendedAffineGroup` after scalar extension to a field `K`, relate its
PrimeSpectrum to the two component fibre spectra and their overlap using the
existing quotient-indexed equalizer/amalgamation data, and prove connectedness
of the descended fibre from the two `HasConnectedFibres` component hypotheses
plus the overlap equality.  After this, move to splitness over strictly
henselian component bases and then the SGA3 uniqueness identification.

Newly checked in the latest invocation:
`lake env lean RequestProject/Concrete/AffineGroupProperties.lean`,
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`,
and
`lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation RequestProject.Conditional.AE3RootCoverQuotientIndexedGlobal`.

Latest progress: advanced the connected-fibre frontier by proving two actual
prerequisites.  In `QuotientBaseGeometry.lean`,
`ideal_le_ker_or_ideal_le_ker_of_inf_eq_bot` now proves that if two component
ideals have zero intersection, every map `R → K` to a field kills one of them;
equivalently, every field-valued point factors through one of the two component
quotient bases.  The component-family specialization
`ComponentIdealFamily.ideal_le_ker_or_ideal_le_ker` packages this for selected
chart ideals.  In `AffineGroupProperties.lean`,
`AffineGroupHopf.HasConnectedFibres.of_coordAlgEquiv` proves that connected
fibres are invariant under an algebra equivalence of represented affine-group
coordinate rings, using the induced `PrimeSpectrum.homeomorphOfRingEquiv`.

Exact current theorem/frontier: prove
`INDAmalgamatedReductivityData.descendedFibresConnected_of_componentFibres`.
The next missing Lean construction is the field-fibre comparison: for any
field algebra `R → K`, use
`ComponentIdealFamily.ideal_le_ker_or_ideal_le_ker` and
`I.selected_inf_eq_bot D.left D.right D.exhaustive` to split into the left or
right component case, install the induced `componentBase` algebra structure on
`K`, and transport connectedness from `D.leftGroup.HasConnectedFibres` or
`D.rightGroup.HasConnectedFibres` across the existing
`chartCoordinateBaseChangeEquiv`.

Failed approaches worth remembering: a field-valued point of `R` cannot be
treated as a field-valued point of both component bases.  It factors through
one component quotient only after using the zero-intersection/component
ideal argument above.  The generic connectedness transport across an
algebra equivalence works; no PrimeSpectrum obstruction appeared.

Exact next mathematical action: build the left/right fibre algebra equivalence
from `K ⊗[R] D.coordinateEqualizer` to `K ⊗[componentBase] D.leftGroup.Coord`
or `K ⊗[componentBase] D.rightGroup.Coord`, by composing tensor associativity
with `chartCoordinateBaseChangeEquiv` under the quotient-induced algebra
structure on `K`; then use
`AffineGroupHopf.HasConnectedFibres.of_coordAlgEquiv` or its proof pattern to
derive `E.DescendedAffineGroup.HasConnectedFibres`.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/QuotientBaseGeometry.lean`,
`lake env lean RequestProject/Concrete/AffineGroupProperties.lean`, and
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

Latest progress: discharged the connected-fibre implication for the reduced
quotient-indexed amalgam.  In
`AE3RepresentedQuotientAffineGroup.lean`, the reduced two-chart namespace now
has the actual chart coordinate base-change equivalence
`chartCoordinateBaseChangeEquiv`, the field-fibre comparison
`chartFieldFiberEquiv`, and the component-base specializations
`leftFieldFiberEquiv` and `rightFieldFiberEquiv`.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`,
`descendedFibresConnected_of_componentFibres` is now a theorem, not an input
field: for each field algebra `R → K`, it uses
`ComponentIdealFamily.ideal_le_ker_or_ideal_le_ker` with
`I.selected_inf_eq_bot D.left D.right D.exhaustive` to show that `K` factors
through one component quotient base, then transports connectedness across the
reduced chart base-change equivalence and the induced PrimeSpectrum
homeomorphism.  Consequently `INDAmalgamatedReductivityData` no longer carries
a caller-supplied `descendedFibresConnected_of_componentFibres` assumption;
its `descendedFibresConnected_proof` is computed from
`componentFibresConnected`.

Exact current theorem/frontier: prove the next Va3 §4.3.6 source step after
connected fibres: component splitness over the strictly henselian quotient
bases and the SGA3 uniqueness/amalgam identification.  The remaining genuine
fields in `INDAmalgamatedReductivityData` are now
`componentGroupsSplit`, `sga3UniquenessIdentifiesAmalgam`, and
`componentwiseClosedEmbeddingIdentifiesClosure`, followed by
`reductive_of_IND_amalgamatedSum`.

Failed approaches worth remembering: Lean does not infer that
`chartBase ... Side.left/right` is the corresponding `componentBase` when
constructing field-fibre tensor products; the working route is to install the
quotient-induced component-base algebra structure on `K`, then explicitly
retype the chart-base algebra and scalar-tower instances through the
`chartBase` pattern match before applying the tensor base-change equivalence.
The older idea of treating a field-valued point as factoring through both
components remains wrong; it factors through exactly one side after the
zero-intersection argument.

Exact next mathematical action: attack `componentGroupsSplit` as a source
theorem rather than as a free field.  Formalize the Va3/SGA3 step that the
local reductive component groups over the strictly henselian component bases
`R/I_left` and `R/I_right` are split, using the actual local reductivity
predicate and the component-base hypotheses; then feed that splitness into the
SGA3 uniqueness/amalgam identification.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedQuotientAffineGroup.lean`,
`lake build RequestProject.Conditional.AE3RepresentedQuotientAffineGroup`, and
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

Latest progress: advanced the post-connected-fibre IND frontier.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`, imported the actual split
reductive predicate from `ReductiveGroupScheme.lean` and proved
`componentGroupsSplit_of_actualLocalReductive`: because this formalization's
`AffineGroupHopf.IsReductive` is definitionally `IsSplitReductive`, actual
local reductivity gives the split component datum pair directly.  The
`INDAmalgamatedReductivityData` splitness field is no longer an arbitrary
Prop-valued family with a separate proof field; it is now the concrete pair
`D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive`.

Latest progress, continued: replaced the arbitrary SGA3 uniqueness Prop with
concrete `SGA3AmalgamIdentificationData`, consisting of a split reductive
global model and a bialgebra coordinate equivalence from that model to
`E.DescendedAffineGroup`.  The theorem
`SGA3AmalgamIdentificationData.descended_isReductive` now transports actual
split reductivity across this equivalence.  Consequently
`INDAmalgamatedReductivityData` no longer carries the monolithic
`reductive_of_IND_amalgamatedSum` field; `globalReductive` derives actual
reductivity from the SGA3 identification and only uses a small adapter
`globalReductive_of_actualReductive` to the caller's endpoint predicate.

Exact current theorem/frontier: the next unresolved mathematical statement is
the componentwise closed-embedding/closure identification after SGA3
uniqueness.  The remaining genuine IND fields are now
`sga3AmalgamIdentification` (concrete split-model equivalence data),
`componentwiseClosedEmbeddingIdentifiesClosure` (still Prop-valued but now
typed against the concrete SGA3 identification data), and the endpoint
predicate adapter.  The shortest next dependency is to make
`componentwiseClosedEmbeddingIdentifiesClosure` concrete, using the source
claim that the morphism to `GL(M)` is a closed embedding because it is a closed
embedding after pullback to each component base `R/I_i`.

Failed approaches worth remembering: treating splitness as a new independent
predicate is unnecessary in this repository, because `AffineGroupHopf.IsReductive`
is already the split SGA3 datum.  The useful move was to replace arbitrary
splitness/uniqueness Props with actual split-reductive data and coordinate
bialgebra equivalence data.  The endpoint remains generic through
`GlobalIsReductiveAffineGroup`, so an adapter from actual reductivity is still
needed unless the downstream global predicate is specialized to
`AffineGroupHopf.IsReductive`.

Exact next mathematical action: define concrete componentwise closed-embedding
identification data for the SGA3 split model/amalgam comparison: actual
component-base closed embeddings for the left/right chart groups into the
ambient representation, plus a theorem/field identifying the transported
global morphism as a closed embedding over `R`.  Then use this data either to
specialize the endpoint predicate to `AffineGroupHopf.IsReductive` or to
remove the remaining Prop-valued closure-identification boundary.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

Latest progress: proved the reduced global ambient coordinate map is an actual
bialgebra homomorphism and connected it to the quotient-indexed global
closed-embedding package.  In
`AE3RepresentedGlobalClosedEmbedding.lean`, the reduced namespace now has
`tensorEvaluationsJointlyInjective_of_flat`, `ambientCoordinateMap_comul`,
`ambientCoordinateBialgHom`, and
`AmbientGlobalEffectivity.ambientCoordinateBialgHom_surjective`.  The
comultiplication proof checks the represented `GL` coordinate entries on the
two native component charts and uses flat tensor-evaluation joint injectivity
to descend the equality to the global tensor square.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`,
`ComponentwiseClosedEmbeddingIdentificationData.ofReducedAmbientEffectivity`
now builds the concrete chartwise/global Hopf-ideal quotient data from the
actual component schematic-closure quotient maps and the proved reduced global
ambient bialgebra map.

Exact current theorem/frontier: the closed-embedding data field can now be
constructed from two remaining source-shaped inputs: reduced ambient chart
compatibility on the overlap and the exact Milnor contracted-kernel equality
packaged as `QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity`.
The next unresolved mathematical statement preventing the Target M chain is to
prove this `AmbientGlobalEffectivity` from the represented reduced overlap
identifications and Milnor patching data, rather than receiving it as an input.

Failed approaches worth remembering: after adding a declaration to
`AE3RepresentedGlobalClosedEmbedding.lean`, `lake env lean` on the downstream
amalgamation file initially reported the new names as unknown because it was
using a stale imported `.olean`; the targeted fix was
`lake build RequestProject.Conditional.AE3RepresentedGlobalClosedEmbedding`.
No chart-quotient adapter was needed: the component chart maps are
definitionally the Hopf-ideal quotient maps from the represented component
closures.

Exact next mathematical action: attack
`QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity` directly.
First prove the reduced ambient chart-compatibility equality by unfolding the
two component quotient restrictions and applying the represented reduced
overlap identification/nilpotent-thickening comparison.  Then prove the
contracted-kernel equality as the Milnor lifting statement for the two
surjective component ambient maps; this will let
`ofReducedAmbientEffectivity` eliminate the remaining closed-embedding input
from the Target M route.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake build RequestProject.Conditional.AE3RepresentedGlobalClosedEmbedding`;
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

Latest progress: attacked the first half of
`QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity`, namely the
reduced ambient chart-compatibility equality.  The direct proof was normalized
inside `AE3RepresentedGlobalClosedEmbedding.lean` to equality of two algebra
maps out of the represented `GL_R` coordinate ring.  Applying
`GeneralLinearCoordinate.algHom_ext_entry` reduced the problem to the expected
entrywise overlap statement:
the left component Hopf-ideal quotient map, restricted to the overlap, and the
right component Hopf-ideal quotient map, restricted via
`quotientRestrictRightDataOfReduced`, must agree on the common global
coordinate entry after base change to `R/(I_left + I_right)`.

Exact current theorem/frontier: prove the component-to-overlap ambient
coordinate formula for represented `GL` entries.  Concretely, after rewriting
with `GeneralLinearCoordinate.coordinateMap_entry`, both sides should be
identified using
`AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom`, the
left/right common-ambient equivalences, and the equality
`representedFullOverlapEquality_ofReduced`.  This is the closest missing
prerequisite for proving `AmbientChartCompatibility`; the contracted-kernel
half of `AmbientGlobalEffectivity` remains next after that.

Failed approaches worth remembering: a broad
`simp only [quotientRestrictLeftData, quotientRestrictRightDataOfReduced,
quotientRestrictRightDataOfEquality,
AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom]` inside
the entrywise proof did not return after several minutes and was interrupted.
The unfinished theorem was removed, and
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
checks again.  Do not retry the broad simplification; instead prove a narrow
lemma exposing the one-tmul quotient-scalar-extension formula for the
left/right pulled component closures in the common overlap ambient.

Exact next mathematical action: add and prove the narrow entrywise
component-overlap formula, likely in `AE3RepresentedQuotientRestrictions.lean`
or immediately adjacent to the reduced global closed-embedding proof.  Use the
closed-subgroup scalar-extension theorem
`quotientScalarExtensionHom_mkAlgHom` directly, then compose with
`representedFullOverlapEquality_ofReduced` to identify the right transported
quotient with the chosen left overlap quotient.  After that, reintroduce
`ambientChartCompatibility` by `GeneralLinearCoordinate.algHom_ext_entry`.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: the entrywise reduced-overlap coordinate comparison has now
been proved on both sides of the global ambient map.  In
`AE3RepresentedQuotientRestrictions.lean`, the source component restrictions
already prove that restricting a represented global `GL_R` coordinate through
the left component closure, respectively through the right component closure
plus `representedFullOverlapEquality_ofReduced` and nilpotent-thickening
recovery, gives the same coordinate class in the chosen left overlap quotient.
In `AE3RepresentedGlobalClosedEmbedding.lean`, these have been connected to
the reduced two-chart global ambient maps as
`restrictLeftAlgHom_ambientToLeft_entry` and
`restrictRightAlgHom_ambientToRight_entry`.  Thus the actual mathematical
entry computation needed for `AmbientChartCompatibility` is checked in the
global reduced namespace, not merely in the component restriction file.

Exact current theorem/frontier: finish the final passage from checked entrywise
equalities to
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`.  The natural
statement is equality of the two composed algebra maps
`D.restrictLeftAlgHom.comp ambientToLeft` and
`D.restrictRightAlgHom.comp ambientToRight`; it should follow from
`GeneralLinearCoordinate.algHom_ext_entry` and the two new entry lemmas.  The
mathematics is now reduced to the standard represented-coordinate extensionality
step; after that, the next half of `AmbientGlobalEffectivity` remains the
contracted-kernel/Milnor lifting equality.

Failed approaches worth remembering: after the two entry lemmas compiled,
adding the composed algebra-map equality theorem with
`GeneralLinearCoordinate.algHom_ext_entry` caused
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
to run silently for roughly a minute or more and was interrupted.  This happened
both with a manual `change` in the extensionality subgoal and with the explicit
proof term
`restrictLeftAlgHom_ambientToLeft_entry.trans
 restrictRightAlgHom_ambientToRight_entry.symm`.  The non-returning theorem was
removed, leaving the file checked.  Do not retry the same all-at-once
extensionality theorem without first reducing the target type or proving a
lighter local extensionality lemma for the reduced overlap coordinate target.
Also remember that importing the new restriction lemmas required rebuilding
`RequestProject.Conditional.AE3RepresentedQuotientRestrictions`; otherwise the
global file saw stale `.olean` contents and reported the names unknown.

Exact next mathematical action: prove a lightweight extensionality bridge for
the reduced overlap target, preferably a local theorem whose statement already
has the composed maps expanded on entries and whose codomain is written using
the explicit public overlap quotient
`LeftOverlapGroup (toComponentClosureData ...) (commonAmbientData ...)` rather
than the heavy `D.overlapGroup.Coord` abbreviation.  Use the two checked entry
lemmas as the only mathematical input.  Once that map equality checks, derive
`ambientChartCompatibility`, then attack
`AmbientKernelMapCondition` as the Milnor contracted-kernel equality.

Newly checked in the latest invocation:
`lake build RequestProject.Conditional.AE3RepresentedQuotientRestrictions`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: the entrywise reduced-overlap coordinate comparison has now
been proved on both sides of the global ambient map.  In
`AE3RepresentedQuotientRestrictions.lean`, the source component restrictions
already prove that restricting a represented global `GL_R` coordinate through
the left component closure, respectively through the right component closure
plus `representedFullOverlapEquality_ofReduced` and nilpotent-thickening
recovery, gives the same coordinate class in the chosen left overlap quotient.
In `AE3RepresentedGlobalClosedEmbedding.lean`, these have been connected to
the reduced two-chart global ambient maps as
`restrictLeftAlgHom_ambientToLeft_entry` and
`restrictRightAlgHom_ambientToRight_entry`.  Thus the actual mathematical
entry computation needed for `AmbientChartCompatibility` is checked in the
global reduced namespace, not merely in the component restriction file.

Exact current theorem/frontier: finish the final passage from checked entrywise
equalities to
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`.  The natural
statement is equality of the two composed algebra maps
`D.restrictLeftAlgHom.comp ambientToLeft` and
`D.restrictRightAlgHom.comp ambientToRight`; it should follow from
`GeneralLinearCoordinate.algHom_ext_entry` and the two new entry lemmas.  The
mathematics is now reduced to the standard represented-coordinate extensionality
step; after that, the next half of `AmbientGlobalEffectivity` remains the
contracted-kernel/Milnor lifting equality.

Failed approaches worth remembering: after the two entry lemmas compiled,
adding the composed algebra-map equality theorem with
`GeneralLinearCoordinate.algHom_ext_entry` caused
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
to run silently for roughly a minute or more and was interrupted.  This happened
both with a manual `change` in the extensionality subgoal and with the explicit
proof term
`restrictLeftAlgHom_ambientToLeft_entry.trans
 restrictRightAlgHom_ambientToRight_entry.symm`.  The non-returning theorem was
removed, leaving the file checked.  Do not retry the same all-at-once
extensionality theorem without first reducing the target type or proving a
lighter local extensionality lemma for the reduced overlap coordinate target.
Also remember that importing the new restriction lemmas required rebuilding
`RequestProject.Conditional.AE3RepresentedQuotientRestrictions`; otherwise the
global file saw stale `.olean` contents and reported the names unknown.

Exact next mathematical action: prove a lightweight extensionality bridge for
the reduced overlap target, preferably a local theorem whose statement already
has the composed maps expanded on entries and whose codomain is written using
the explicit public overlap quotient
`LeftOverlapGroup (toComponentClosureData ...) (commonAmbientData ...)` rather
than the heavy `D.overlapGroup.Coord` abbreviation.  Use the two checked entry
lemmas as the only mathematical input.  Once that map equality checks, derive
`ambientChartCompatibility`, then attack
`AmbientKernelMapCondition` as the Milnor contracted-kernel equality.

Newly checked in the latest invocation:
`lake build RequestProject.Conditional.AE3RepresentedQuotientRestrictions`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: attacked the first half of
`QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity`, namely the
reduced ambient chart-compatibility equality.  The direct proof was normalized
inside `AE3RepresentedGlobalClosedEmbedding.lean` to equality of two algebra
maps out of the represented `GL_R` coordinate ring.  Applying
`GeneralLinearCoordinate.algHom_ext_entry` reduced the problem to the expected
entrywise overlap statement:
the left component Hopf-ideal quotient map, restricted to the overlap, and the
right component Hopf-ideal quotient map, restricted via
`quotientRestrictRightDataOfReduced`, must agree on the common global
coordinate entry after base change to `R/(I_left + I_right)`.

Exact current theorem/frontier: prove the component-to-overlap ambient
coordinate formula for represented `GL` entries.  Concretely, after rewriting
with `GeneralLinearCoordinate.coordinateMap_entry`, both sides should be
identified using
`AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom`, the
left/right common-ambient equivalences, and the equality
`representedFullOverlapEquality_ofReduced`.  This is the closest missing
prerequisite for proving `AmbientChartCompatibility`; the contracted-kernel
half of `AmbientGlobalEffectivity` remains next after that.

Failed approaches worth remembering: a broad
`simp only [quotientRestrictLeftData, quotientRestrictRightDataOfReduced,
quotientRestrictRightDataOfEquality,
AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom]` inside
the entrywise proof did not return after several minutes and was interrupted.
The unfinished theorem was removed, and
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
checks again.  Do not retry the broad simplification; instead prove a narrow
lemma exposing the one-tmul quotient-scalar-extension formula for the
left/right pulled component closures in the common overlap ambient.

Exact next mathematical action: add and prove the narrow entrywise
component-overlap formula, likely in `AE3RepresentedQuotientRestrictions.lean`
or immediately adjacent to the reduced global closed-embedding proof.  Use the
closed-subgroup scalar-extension theorem
`quotientScalarExtensionHom_mkAlgHom` directly, then compose with
`representedFullOverlapEquality_ofReduced` to identify the right transported
quotient with the chosen left overlap quotient.  After that, reintroduce
`ambientChartCompatibility` by `GeneralLinearCoordinate.algHom_ext_entry`.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: advanced the comultiplication half of the reduced ambient
bialgebra upgrade in `AE3RepresentedGlobalClosedEmbedding.lean`.  Added the
local chart-coordinate algebra instance needed for dependent native chart
tensors, proved
`tensorEvaluation_ambientCoordinateMap_tmul` (tensor evaluation of two images
under the reduced ambient equalizer map is the native tensor of the two
component ambient images), and proved the entrywise chart comultiplication
calculation
`tensorEvaluation_ambientCoordinateMap_comul_entry` for both reduced charts.
The entry proof uses the represented `GL` formula
`GeneralLinearCoordinate.comulAlgHom_entry`, the component closed-subgroup
Hopf quotient equation `HopfIdeal.comul_mk`, and the already proved tensor
evaluation bridge.

Exact current theorem/frontier: the reduced ambient coordinate map now has
surjectivity from `AmbientGlobalEffectivity`, preserves the descended counit,
and satisfies the native chart comultiplication equation on every represented
matrix entry of `GL(M)`.  The remaining step to obtain a genuine bialgebra map
is to globalize this entrywise chart statement from generators to all elements
of `GeneralLinearCoordinate.Coordinate G.Index R`, then use reduced tensor
joint injectivity to prove the global comultiplication equation.

Failed approaches worth remembering: trying to refold the chartwise finite
sum manually with `rw [← map_sum]` did not match.  The successful proof keeps
the component Hopf ideal `K`, rewrites `HopfIdeal.comul_mk K entry` by
`GeneralLinearCoordinate.comulAlgHom_entry`, then closes with
`simpa [K, map_sum, TensorProduct.map_tmul]`.

Exact next mathematical action: prove
`ambientCoordinateMap_comul` by applying `GeneralLinearCoordinate.algHom_ext_entry`
to the two algebra maps into `D.coordinateEqualizer ⊗[R] D.coordinateEqualizer`;
for each entry, apply the reduced tensor-evaluation joint-injectivity theorem
and discharge the left/right chart evaluations with
`tensorEvaluation_ambientCoordinateMap_comul_entry` and
`tensorEvaluation_descendedAffineGroupOfFlat_comul`.  Then package
`ambientCoordinateMap` as a `BialgHom` using the already proved
`ambientCoordinateMap_counit`.

Newly checked in this invocation:
`lake build RequestProject.Conditional.AE3RepresentedGlobalClosedEmbedding`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: advanced the reduced ambient-map bialgebra upgrade in
`AE3RepresentedGlobalClosedEmbedding.lean` by proving the counit half.  Added
the local scalar-tower instances needed to restrict component chart counits to
the global base, proved chartwise counit compatibility for the reduced ambient
quotient maps:
`QuotientIndexedTwoChartReducedDiagram.ambientToLeft_counit` and
`ambientToRight_counit`, added the reduced base joint-injectivity lemma
`componentQuotient_left_right_jointlyInjective`, and used these with
`chartBaseMap_descendedAffineGroupOfFlat_counit` to prove
`ambientCoordinateMap_counit` for the concrete reduced global equalizer map.

Exact current theorem/frontier: the reduced ambient coordinate map now has
surjectivity (from the contracted-kernel Milnor condition) and preserves the
descended counit.  The remaining bialgebra upgrade is exactly the
comultiplication equation:
`Algebra.TensorProduct.map ambientCoordinateMap ambientCoordinateMap` after
the represented `GL` comultiplication must equal the descended
comultiplication after `ambientCoordinateMap`.  This should be proved after
both reduced tensor evaluations using the native tensor joint-injectivity
theorem and the chart restriction theorem
`tensorEvaluation_descendedAffineGroupOfFlat_comul`.

Failed approaches worth remembering: the existing
`chartBaseMap_jointlyInjective` theorem in `AE3RepresentedQuotientAffineGroup`
belongs to the older namespace and was not available for the reduced global
closed-embedding namespace.  The correct move was to prove the reduced
component quotient joint-injectivity directly from
`I.selected_inf_eq_bot D.left D.right D.exhaustive`.

Exact next mathematical action: prove the tensor-evaluation compatibility for
the reduced ambient map, first chartwise:
evaluating `(Algebra.TensorProduct.map ambientCoordinateMap ambientCoordinateMap) z`
on the left/right chart equals the native tensor of
`ambientToLeft`/`ambientToRight` applied to `z`.  Then specialize to
`z = (GeneralLinearCoordinate.affineGroup G.Index R).comulAlgHom a`, use
component closed-subgroup quotient bialgebra compatibility plus
`GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_comul`, and conclude
the global comultiplication equation by reduced tensor joint injectivity.

Newly checked in this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: ported the represented global ambient closed-embedding
algebra to the source-ordered reduced two-chart diagram in
`AE3RepresentedGlobalClosedEmbedding.lean`.  The reduced namespace now has the
global represented ambient `globalIntegralAmbient`, the two component quotient
coordinate maps `ambientToLeft` and `ambientToRight`, their surjectivity, the
reduced overlap compatibility/contracted-kernel effectivity predicates, the
actual reduced global equalizer map `ambientCoordinateMap`, its left/right
evaluation formulas, the kernel intersection computation, and the Milnor
surjectivity criterion
`ambientCoordinateMap_surjective_of_kernel_map_eq` plus the bundled
`AmbientGlobalEffectivity.coordinateMap_surjective`.

Exact current theorem/frontier: the algebraic reduced global ambient map and
its surjectivity-from-kernel-equality theorem are now available.  The remaining
closed-embedding construction still needs the bialgebra upgrade: prove that
the reduced `ambientCoordinateMap` preserves counit and comultiplication when
the target equalizer is viewed as the descended affine group
`descendedAffineGroupOfFlat`/`E.DescendedAffineGroup`.  After that, combine the
resulting surjective bialgebra map with
`HopfIdeal.quotientKerOfSurjectiveBialgEquiv` and
`ComponentwiseClosedEmbeddingIdentificationData.ofSurjectiveBialgHom`.

Failed approaches worth remembering: do not try to use the nonreduced
`QuotientIndexedTwoChartDiagram.ambientCoordinateMap` directly for the reduced
global theorem; its namespace and overlap path are different.  The useful
route was to port the Milnor algebra argument to
`QuotientIndexedTwoChartReducedDiagram`, keeping the contracted-kernel
condition as the exact source mathematical boundary for surjectivity.  The
next proof should not introduce another closed-embedding data field; it should
upgrade this concrete reduced algebra map to a bialgebra hom.

Exact next mathematical action: prove reduced `ambientCoordinateMap` counit
and comultiplication compatibility.  Use the component closed-subgroup quotient
maps as bialgebra maps, `GeneralLinearCoordinate.coordinateMap` base-change
compatibility, and the descended chart restriction theorems
`chartBaseMap_descendedAffineGroupOfFlat_counit` and
`tensorEvaluation_descendedAffineGroupOfFlat_comul` to verify the two bialgebra
hom equations after left/right chart evaluation.

Newly checked in this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: proved the Hopf-algebraic first isomorphism theorem for
surjective bialgebra morphisms in `RequestProject/Concrete/HopfIdeal.lean`.
The new `HopfIdeal.quotientKerBialgHom` is the lifted quotient-to-target
bialgebra map through the Hopf kernel, with generator formula
`quotientKerBialgHom_mk`; `HopfIdeal.quotientKerOfSurjectiveBialgEquiv`
identifies the target bialgebra with the quotient by this kernel.  This is the
mathematical mechanism needed to turn a proven surjective coordinate map into
an actual Hopf ideal and quotient coordinate equivalence, rather than carrying
a closed-embedding conclusion as data.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`,
`ComponentwiseClosedEmbeddingIdentificationData.ofSurjectiveBialgHom` now
constructs the concrete chartwise/global closed-embedding package from actual
surjective bialgebra maps by applying this first-isomorphism theorem.

Exact current theorem/frontier: the remaining closed-embedding boundary has
been pushed from "supply Hopf ideals and quotient equivalences" to the genuine
source statement that the represented ambient coordinate maps are surjective
bialgebra maps.  The next unresolved mathematical statement is the reduced
global ambient map from the coordinate algebra of the representation ambient
(the `GL(M)` coordinate Hopf algebra over `R`) to
`E.DescendedAffineGroup.Coord`, together with compatibility with
comultiplication/counit and surjectivity derived from the component closed
embeddings plus the reduced equalizer.

Failed approaches worth remembering: attempting to compose the quotient
projection forward with the original bialgebra map was directionally wrong for
the quotient-to-target equivalence; the correct construction is the lifted
map `A / ker(f) -> B`, checked as a bialgebra hom on quotient generators.
Also, `lake env lean` on a downstream file can see stale imported oleans after
editing a dependency; rebuilding the specific dependency
`RequestProject.Concrete.HopfIdeal` fixed the unknown-constant failure.

Exact next mathematical action: build the reduced analogue of the represented
global ambient coordinate map as a bialgebra hom, starting from
`AE3RepresentedGlobalClosedEmbedding.lean`'s nonreduced
`ambientCoordinateMap`/surjectivity argument and the reduced equalizer maps.
Once its bialgebra-map structure and surjectivity are proved, feed it, together
with the component quotient maps, into
`ComponentwiseClosedEmbeddingIdentificationData.ofSurjectiveBialgHom` to remove
the remaining source-supplied closed-embedding data field.

Newly checked in this invocation:
`lake env lean RequestProject/Concrete/HopfIdeal.lean`;
`lake build RequestProject.Concrete.HopfIdeal`;
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

Latest progress: made the componentwise closed-embedding/closure identification
concrete in `AE3QuotientIndexedGlobalAmalgamation.lean`.
`ComponentwiseClosedEmbeddingIdentificationData` now records, for the two
actual quotient chart bases, chart ambient affine groups, Hopf ideals cutting
out the component chart groups, and bialgebra quotient equivalences to the
left/right chart affine groups.  It also records a global ambient affine group
over `R`, a global Hopf ideal, and a bialgebra quotient equivalence to
`E.DescendedAffineGroup`.  The derived
`globalClosedSubgroup`, `chartClosedSubgroup`, and
`global_inclusion_isClosedImmersion` expose the actual closed-subgroup and
closed-immersion content.  `INDAmalgamatedReductivityData` no longer has a
Prop-valued `componentwiseClosedEmbeddingIdentifiesClosure`; the field now
returns this concrete closed-embedding identification data typed against the
concrete `SGA3AmalgamIdentificationData`.

Exact current theorem/frontier: all three Va3 §4.3.6 final-step placeholders
inside `INDAmalgamatedReductivityData` have been narrowed to actual typed
data/proofs: connected fibres are proved, component splitness is an actual
split-reductive datum pair, SGA3 uniqueness is split-model/equivalence data,
and componentwise closed embedding is Hopf-ideal/equivalence data.  The
remaining frontier is to construct `sga3AmalgamIdentification` and
`ComponentwiseClosedEmbeddingIdentificationData` from the represented source
root/closure data rather than receiving them as fields, and to specialize or
eliminate the endpoint adapter `globalReductive_of_actualReductive`.

Failed approaches worth remembering: do not reintroduce a bare
`IsClosedEmbedding`/`IsClosedSubgroup` predicate.  The project's concrete
closed embedding carrier is a Hopf ideal in an ambient coordinate algebra plus
a quotient bialgebra equivalence to the represented subgroup.  For the
quotient-indexed charts, the chart ambient lives over the actual component
base `chartBase ... side`, not over `R`.

Exact next mathematical action: connect the newly concrete
`ComponentwiseClosedEmbeddingIdentificationData` to existing represented
global closed-embedding mathematics, especially
`AE3RepresentedGlobalClosedEmbedding.lean` and the proved coordinate-map
surjectivity/localization results.  The goal is to build the global Hopf ideal
and quotient bialgebra equivalence from component closed embeddings and the
reduced equalizer, eliminating the remaining source-supplied closed-embedding
data field.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

Latest progress: proved the reduced global ambient coordinate map is an actual
bialgebra homomorphism and connected it to the quotient-indexed global
closed-embedding package.  In
`AE3RepresentedGlobalClosedEmbedding.lean`, the reduced namespace now has
`tensorEvaluationsJointlyInjective_of_flat`, `ambientCoordinateMap_comul`,
`ambientCoordinateBialgHom`, and
`AmbientGlobalEffectivity.ambientCoordinateBialgHom_surjective`.  The
comultiplication proof checks the represented `GL` coordinate entries on the
two native component charts and uses flat tensor-evaluation joint injectivity
to descend the equality to the global tensor square.  In
`AE3QuotientIndexedGlobalAmalgamation.lean`,
`ComponentwiseClosedEmbeddingIdentificationData.ofReducedAmbientEffectivity`
now builds the concrete chartwise/global Hopf-ideal quotient data from the
actual component schematic-closure quotient maps and the proved reduced global
ambient bialgebra map.

Exact current theorem/frontier: the closed-embedding data field can now be
constructed from two remaining source-shaped inputs: reduced ambient chart
compatibility on the overlap and the exact Milnor contracted-kernel equality
packaged as `QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity`.
The next unresolved mathematical statement preventing the Target M chain is to
prove this `AmbientGlobalEffectivity` from the represented reduced overlap
identifications and Milnor patching data, rather than receiving it as an input.

Failed approaches worth remembering: after adding a declaration to
`AE3RepresentedGlobalClosedEmbedding.lean`, `lake env lean` on the downstream
amalgamation file initially reported the new names as unknown because it was
using a stale imported `.olean`; the targeted fix was
`lake build RequestProject.Conditional.AE3RepresentedGlobalClosedEmbedding`.
No chart-quotient adapter was needed: the component chart maps are
definitionally the Hopf-ideal quotient maps from the represented component
closures.

Exact next mathematical action: attack
`QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity` directly.
First prove the reduced ambient chart-compatibility equality by unfolding the
two component quotient restrictions and applying the represented reduced
overlap identification/nilpotent-thickening comparison.  Then prove the
contracted-kernel equality as the Milnor lifting statement for the two
surjective component ambient maps; this will let
`ofReducedAmbientEffectivity` eliminate the remaining closed-embedding input
from the Target M route.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake build RequestProject.Conditional.AE3RepresentedGlobalClosedEmbedding`;
`lake env lean RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.
Latest progress: attacked the first half of
`QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity`, namely the
reduced ambient chart-compatibility equality.  The direct proof was normalized
inside `AE3RepresentedGlobalClosedEmbedding.lean` to equality of two algebra
maps out of the represented `GL_R` coordinate ring.  Applying
`GeneralLinearCoordinate.algHom_ext_entry` reduced the problem to the expected
entrywise overlap statement:
the left component Hopf-ideal quotient map, restricted to the overlap, and the
right component Hopf-ideal quotient map, restricted via
`quotientRestrictRightDataOfReduced`, must agree on the common global
coordinate entry after base change to `R/(I_left + I_right)`.

Exact current theorem/frontier: prove the component-to-overlap ambient
coordinate formula for represented `GL` entries.  Concretely, after rewriting
with `GeneralLinearCoordinate.coordinateMap_entry`, both sides should be
identified using
`AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom`, the
left/right common-ambient equivalences, and the equality
`representedFullOverlapEquality_ofReduced`.  This is the closest missing
prerequisite for proving `AmbientChartCompatibility`; the contracted-kernel
half of `AmbientGlobalEffectivity` remains next after that.

Failed approaches worth remembering: a broad
`simp only [quotientRestrictLeftData, quotientRestrictRightDataOfReduced,
quotientRestrictRightDataOfEquality,
AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom]` inside
the entrywise proof did not return after several minutes and was interrupted.
The unfinished theorem was removed, and
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
checks again.  Do not retry the broad simplification; instead prove a narrow
lemma exposing the one-tmul quotient-scalar-extension formula for the
left/right pulled component closures in the common overlap ambient.

Exact next mathematical action: add and prove the narrow entrywise
component-overlap formula, likely in `AE3RepresentedQuotientRestrictions.lean`
or immediately adjacent to the reduced global closed-embedding proof.  Use the
closed-subgroup scalar-extension theorem
`quotientScalarExtensionHom_mkAlgHom` directly, then compose with
`representedFullOverlapEquality_ofReduced` to identify the right transported
quotient with the chosen left overlap quotient.  After that, reintroduce
`ambientChartCompatibility` by `GeneralLinearCoordinate.algHom_ext_entry`.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: the entrywise reduced-overlap coordinate comparison has now
been proved on both sides of the global ambient map.  In
`AE3RepresentedQuotientRestrictions.lean`, the source component restrictions
already prove that restricting a represented global `GL_R` coordinate through
the left component closure, respectively through the right component closure
plus `representedFullOverlapEquality_ofReduced` and nilpotent-thickening
recovery, gives the same coordinate class in the chosen left overlap quotient.
In `AE3RepresentedGlobalClosedEmbedding.lean`, these have been connected to
the reduced two-chart global ambient maps as
`restrictLeftAlgHom_ambientToLeft_entry` and
`restrictRightAlgHom_ambientToRight_entry`.  Thus the actual mathematical
entry computation needed for `AmbientChartCompatibility` is checked in the
global reduced namespace, not merely in the component restriction file.

Exact current theorem/frontier: finish the final passage from checked entrywise
equalities to
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`.  The natural
statement is equality of the two composed algebra maps
`D.restrictLeftAlgHom.comp ambientToLeft` and
`D.restrictRightAlgHom.comp ambientToRight`; it should follow from
`GeneralLinearCoordinate.algHom_ext_entry` and the two new entry lemmas.  The
mathematics is now reduced to the standard represented-coordinate extensionality
step; after that, the next half of `AmbientGlobalEffectivity` remains the
contracted-kernel/Milnor lifting equality.

Failed approaches worth remembering: after the two entry lemmas compiled,
adding the composed algebra-map equality theorem with
`GeneralLinearCoordinate.algHom_ext_entry` caused
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
to run silently for roughly a minute or more and was interrupted.  This happened
both with a manual `change` in the extensionality subgoal and with the explicit
proof term
`restrictLeftAlgHom_ambientToLeft_entry.trans
 restrictRightAlgHom_ambientToRight_entry.symm`.  The non-returning theorem was
removed, leaving the file checked.  Do not retry the same all-at-once
extensionality theorem without first reducing the target type or proving a
lighter local extensionality lemma for the reduced overlap coordinate target.
Also remember that importing the new restriction lemmas required rebuilding
`RequestProject.Conditional.AE3RepresentedQuotientRestrictions`; otherwise the
global file saw stale `.olean` contents and reported the names unknown.

Exact next mathematical action: prove a lightweight extensionality bridge for
the reduced overlap target, preferably a local theorem whose statement already
has the composed maps expanded on entries and whose codomain is written using
the explicit public overlap quotient
`LeftOverlapGroup (toComponentClosureData ...) (commonAmbientData ...)` rather
than the heavy `D.overlapGroup.Coord` abbreviation.  Use the two checked entry
lemmas as the only mathematical input.  Once that map equality checks, derive
`ambientChartCompatibility`, then attack
`AmbientKernelMapCondition` as the Milnor contracted-kernel equality.

Newly checked in the latest invocation:
`lake build RequestProject.Conditional.AE3RepresentedQuotientRestrictions`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: attempted the next extensionality bridge from the checked
entrywise reduced-overlap coordinate equalities to equality of the two composed
algebra maps.  Two formulations were tested in
`AE3RepresentedGlobalClosedEmbedding.lean`: first the composed maps cast to the
fully explicit left-overlap quotient coordinate ring and proved by the primitive
`IsLocalization.algHom_ext`/`MvPolynomial.algHom_ext` steps; then the same map
comparison using a named `explicitReducedOverlapCoord` abbreviation and
`GeneralLinearCoordinate.algHom_ext_entry`.  Both formulations entered the same
non-returning elaboration/checking path and were interrupted.  The attempted
bridge theorems were removed, preserving the checked entry lemmas
`restrictLeftAlgHom_ambientToLeft_entry` and
`restrictRightAlgHom_ambientToRight_entry` as the current verified progress.

Exact current theorem/frontier: the mathematical equality on generators is
complete; the remaining frontier is a Lean-efficient extensionality principle
for the represented `GL_R` coordinate ring into the reduced overlap quotient
coordinate algebra.  The desired theorem is still
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`, and its only
missing prerequisite is a bridge from equality on every
`GeneralLinearCoordinate.entry G.Index R p q` to equality of the two composed
maps into `D.overlapGroup.Coord`, without forcing Lean to elaborate the full
reduced overlap quotient/cast expression at every step.

Failed approaches worth remembering: do not retry either all-at-once map
extensionality formulation.  The explicit-codomain theorem with primitive
`IsLocalization.algHom_ext` and `MvPolynomial.algHom_ext` did not return after
about 150 seconds.  The named-coordinate variant using
`explicitReducedOverlapCoord` and `GeneralLinearCoordinate.algHom_ext_entry`
also did not return after about 90 seconds.  This indicates that the blocker is
not merely unfolding `D.overlapGroup.Coord`; it is the localized-coordinate
extensionality elaboration against this heavily dependent reduced-overlap
codomain.  The file was restored and checked after removing these attempts.

Exact next mathematical action: prove a specialized, low-elaboration
coordinate-ring extensionality lemma outside the heavy reduced diagram context.
A promising route is to add a general helper near `GeneralLinearCoordinate` or
in the global closed-embedding file that takes two already-formed maps
`f g : GeneralLinearCoordinate.Coordinate n R ->ₐ[R] A` and an explicit
entry-equality hypothesis, with all codomain algebra/typeclass arguments fixed
before entering the reduced diagram.  Then instantiate that helper using the two
checked entry lemmas.  If even that helper is too expensive, inspect the
localization presentation of `GeneralLinearCoordinate.Coordinate` and prove the
bridge by first packaging the two composed maps as maps out of the polynomial
coordinate algebra, only applying localization extensionality after the target
maps are definitionally small.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: tested the proposed low-elaboration pointwise coordinate
extensionality helper for represented `GL` coordinates.  A general theorem
`GeneralLinearCoordinate.algHom_ext_entry_apply` was added temporarily near
`algHom_ext_entry` and checked in `RequestProject/Concrete/GeneralLinearHopf.lean`.
It was then instantiated in the reduced global closed-embedding proof in two
ways: directly on the composed maps, and with the composed maps first bound as
local `f` and `g` into `D.overlapGroup.Coord`.  Both reduced-diagram
instantiations again entered the same non-returning elaboration/checking path
and were interrupted.  Since the helper did not remove a Target M assumption and
would be an unused consequence wrapper, it was removed.  The verified retained
mathematical progress remains the two global entry lemmas
`restrictLeftAlgHom_ambientToLeft_entry` and
`restrictRightAlgHom_ambientToRight_entry`.

Exact current theorem/frontier: prove
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`.  Equality on
all matrix coordinate generators is already available in the reduced global
namespace.  The unresolved prerequisite is now sharper: avoid applying the
localized represented-`GL` extensionality principle while the codomain is the
full dependent reduced-overlap quotient algebra.  The next viable path is to
factor the two composed maps through a smaller/presentation-level target before
localization extensionality, or to prove compatibility by structural recursion
through the coordinate-map construction if such an induction/eliminator is
available for `GeneralLinearCoordinate.Coordinate`.

Failed approaches worth remembering: the following did not return and should
not be retried unchanged: all-at-once `GeneralLinearCoordinate.algHom_ext_entry`;
explicit-codomain primitive `IsLocalization.algHom_ext`/`MvPolynomial.algHom_ext`;
named explicit overlap coordinate abbreviation; pointwise helper
`algHom_ext_entry_apply`; and the local `let f`, `let g` pointwise-helper
instantiation.  The repeated failure after moving the helper out of the reduced
context shows that the remaining problem is not merely repeated elaboration of
the theorem term, but instantiating coordinate-ring localization extensionality
against this codomain/composite-map pair.

Exact next mathematical action: inspect the presentation of
`GeneralLinearCoordinate.coordinateMap`, `Coordinate`, and the quotient maps to
find a smaller pre-localization statement.  Try to prove the compatibility first
on the polynomial coordinate algebra underlying `GL` entries, where
`MvPolynomial.algHom_ext` sees only the entry maps, and then transport that
statement through the specific localization/universal property with target maps
already fixed.  If the coordinate presentation does not expose such a route,
attack the closest prerequisite by proving an explicit lemma that the two
composed maps agree on the image of the polynomial coordinate algebra and on the
inverted determinant separately.

Newly checked in the latest invocation:
`lake env lean RequestProject/Concrete/GeneralLinearHopf.lean`;
`lake build RequestProject.Concrete.GeneralLinearHopf`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Latest progress: inspected the represented `GL` coordinate presentation in
`GeneralLinearCoordinate.lean`/`GeneralLinearHopf.lean` and tested two smaller
pre-localization routes toward `AmbientChartCompatibility`.  First, the two
composed maps were compared via the universal matrix construction:
prove equality of `matrixUnitOfPoint` from the checked entry lemmas, then use
`pointOfMatrix_matrixUnitOfPoint` to recover equality of maps.  Second, the
localization denominator was isolated by trying to prove that the two composed
maps agree on the image of `universalDeterminant`.  Both attempts still entered
non-returning checking/elaboration paths in
`AE3RepresentedGlobalClosedEmbedding.lean` and were interrupted.  The attempted
theorems were removed, leaving the file checked and preserving only the already
verified entry lemmas.

Exact current theorem/frontier: `AmbientChartCompatibility` remains the
frontier.  Equality on all matrix entries is proved, but every attempt to use
standard `GL` coordinate extensionality, the universal matrix equivalence, or
just the determinant denominator against the codomain `D.overlapGroup.Coord`
causes non-returning elaboration.  The obstruction is now localized to the
interaction between the reduced overlap quotient codomain and any theorem that
packages the composed maps as full algebra maps out of
`GeneralLinearCoordinate.Coordinate G.Index R`.

Failed approaches worth remembering: in addition to the previous failed
`algHom_ext_entry`/primitive localization/pointwise-helper attempts, do not retry
unchanged the universal-matrix proof using
`pointOfMatrix_matrixUnitOfPoint`, nor the isolated determinant-denominator
lemma using `det_matrixOfPoint`.  Both were smaller mathematically but still did
not return after roughly 150 and 120 seconds respectively.  The successful
restore check was
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

Exact next mathematical action: avoid forming the composed maps with codomain
`D.overlapGroup.Coord` during the extensionality step.  Instead, inspect the
actual definitions of `quotientRestrictLeftData` and
`quotientRestrictRightDataOfReduced` and try to prove compatibility directly by
structural induction/elimination on localized elements after rewriting both
restrictions to the same explicit quotient map, or find an existing theorem for
localization equality that takes equality of underlying ring-hom compositions
without packaging dependent `AlgHom` values.  The target remains deriving
`AmbientChartCompatibility`; after that, attack `AmbientKernelMapCondition`.

Newly checked in the latest invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.

---
Invocation checkpoint - Target M continuation (2026-08-23)

Mathematical progress made: proved and retained a new checked polynomial-level
compatibility theorem in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`:
`QuotientIndexedTwoChartReducedDiagram.restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`.
It shows that the left and right reduced overlap composites agree on every
image of the polynomial matrix-coordinate algebra
`GeneralLinearCoordinate.MatrixPolynomial G.Index R` inside the represented
`GL` coordinate localization.  The proof uses `MvPolynomial.induction_on`, the
previously checked left/right entry restriction lemmas for the `X (i,j)` step,
and map-add/map-mul/map-constant algebra compatibility for the polynomial
structure.  This is genuine source mathematics toward `AmbientChartCompatibility`:
it proves compatibility on all polynomial numerators, including the universal
determinant numerator, without forming full equality of localized coordinate
maps.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  The unresolved mathematical step is extending the
new verified polynomial-numerator equality across the determinant localization
of `GeneralLinearCoordinate.Coordinate G.Index R` to arbitrary localized
coordinates in the reduced overlap codomain `D.overlapGroup.Coord`.

Failed approaches worth remembering: two direct extensions from the new
polynomial theorem were attempted and removed after non-returning targeted Lean
checks.  First, an `ambientChartCompatibility` proof using
`IsLocalization.ringHom_ext` with the base explicitly pinned to
`GeneralLinearCoordinate.MatrixPolynomial G.Index R` still did not return after
about 90 seconds.  Second, a denominator-clearing proof by
`Localization.induction_on`, rewriting `Localization.mk_eq_mk'`, multiplying by
the denominator unit, and using `IsLocalization.mk'_spec` for the two composites
also did not return after about 90 seconds.  Do not retry these exact proof
scripts unchanged.  Unlike earlier failed attempts, the retained polynomial
lemma itself checks and should be used as the numerator compatibility input.

Exact next mathematical action: prove a small standalone localization lemma in a
low-dependency file or a tiny local section, with abstract rings
`A`, `S = Localization.Away f`, target `B`, and two ring homs `u v : S ->+* B`.
The lemma should assume pointwise equality
`∀ p : A, u (algebraMap A S p) = v (algebraMap A S p)` and prove
`∀ x : S, u x = v x`, preferably by a carefully isolated `Localization.induction_on`
/ `IsLocalization.mk'_spec` denominator-clearing proof.  Verify that abstract
lemma first on simple type variables before instantiating it in the reduced AE3
context with
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`.  This
should move the expensive localization reasoning out of the dependent reduced
overlap codomain and leave only a small instantiation step.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings).  No `.codex-runs/TARGET_M_COMPLETE`
or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, localization prerequisite)

Mathematical progress made: proved and retained two checked localization
extensionality lemmas in `RequestProject/Concrete/GeneralLinearCoordinate.lean`:
`GeneralLinearCoordinate.away_ext_apply` and
`GeneralLinearCoordinate.coordinate_ext_apply`.  The first is the abstract
mathematical statement that two ring maps out of an away localization agree on
all localized elements once they agree on the source ring.  The second
specializes this to the represented `GL` coordinate algebra
`Coordinate n k = Localization.Away (universalDeterminant n k)`, so equality on
the polynomial matrix-coordinate subalgebra implies equality on every
represented `GL` coordinate.  This discharges the standalone localization
prerequisite identified in the previous checkpoint.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.  The
available verified inputs are now:
1. the left and right entry restriction lemmas;
2. `restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`,
   proving equality on all polynomial matrix-coordinate numerators;
3. `GeneralLinearCoordinate.coordinate_ext_apply`, proving the abstract
   extension from polynomial numerators to all localized `GL` coordinates.
The remaining problem is the Lean integration step: instantiate
`coordinate_ext_apply` against the two reduced overlap composites without
triggering non-returning elaboration in the dependent codomain
`D.overlapGroup.Coord`.

Failed approaches worth remembering: after `coordinate_ext_apply` checked, an
`ambientChartCompatibility` theorem in the reduced AE3 namespace was attempted
using local ring homs `f` and `g` for the two overlap composites and then
applying `coordinate_ext_apply` to the verified polynomial theorem.  Both the
explicit `change` version and the minimized direct function-hypothesis version
failed to return after about 90 seconds and were removed.  Do not retry this
same local-`let f/g` instantiation unchanged.  The failure is now narrowed to
instantiating the checked coordinate-localization lemma in the full reduced AE3
context, not to the localization mathematics itself.

Exact next mathematical action: introduce named reduced-overlap composite
ring-hom definitions, or an equivalent small local abstraction, whose types are
fixed before the compatibility proof:
`leftOverlapCompositeRingHom` and `rightOverlapCompositeRingHom` from
`GeneralLinearCoordinate.Coordinate G.Index R` to `D.overlapGroup.Coord`.  Then
prove a separate polynomial-subalgebra equality theorem for these named maps by
wrapping the already checked
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply` with no
large `change` block.  Finally instantiate
`GeneralLinearCoordinate.coordinate_ext_apply` on the named maps, and unfold the
names only in the final short proof of `AmbientChartCompatibility`.  This is not
generic adapter work; it is the next integration step needed to connect the
proved localization mathematics to the Target M compatibility assumption.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, target normalization made scheme-theoretic)

A fresh global R1--R7 rescan was required because the preceding cycle removed
the abstract ICM predicate and reached the next genuine R6 source boundary.
R6 remains globally highest leverage: `Va3Lemma623TransferTheorem` is still a
literal input to `TargetMSpine`; R2A is connected but augments rather than
supplies that input; R1 has a substantially larger construction cone; and
R3--R5 do not presently offer a shorter production edge into the endpoint.

Mathematical progress: the target normalization conclusion of
`Va3Lemma623TransferTheorem`, `gst_8_2_4_preabelian_transfer`, and
`TargetMConclusion` no longer uses the caller-chosen
`ModelGeometryBoundary.IsNormalizationOfIn` predicate. A new
`GenericToModelMap` carries the actual morphism from the selected target
generic Shimura variety to `baseModelOverTargetPrime`, together with the
quasi-compact and quasi-separated hypotheses needed by Mathlib's relative
normalization. The target claim is now exactly
`SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i)`, meaning the produced
model is isomorphic over the base model to the actually constructed relative
normalization.

This concrete normalization statement now reaches the authoritative
`TargetMSpine` and the Vasiu-pro-etale endpoint. `R6Regression` consumes it to
derive the actual `AlgebraicGeometry.IsIntegralHom (n ≫ i)` property of the
target normalization morphism. Thus the endpoint exposes a genuine geometric
consequence unavailable from the former arbitrary boundary predicate.

Exact current production frontier: construct `Va3Lemma623TransferTheorem D`.
Its target output now contains an actual generic-to-model map, actual relative
normalization, and the concrete generic-fibre/extension-property ICM notion.
The remaining normalization abstraction is source-side only:
`CorrectedPreabelianTransferData.coverNormalization_isNormalization` still uses
`B.IsNormalizationOfIn`, because the carrier does not yet contain the actual
map from the cover generic Shimura variety to `baseModel`. The genuinely
external target facts remaining in the Va3/Va6 theorem are production of the
open-and-closed component, the pro-etale cover, and transfer of the actual ICM
clauses along the derived isogeny.

Failed approaches / constraints worth remembering: an actual normalization
cannot be indexed only by a generic scheme; it requires a specified
generic-to-model morphism and QC/QS hypotheses. These are now bundled as
mathematical data, not replaced by another proposition. Removing the
source-side boundary immediately would also require rebuilding the concrete
DVR nonvacuity model as the normalization of `Spec O_(v)` in
`Spec Frac(O_(v))`; do not replace that proof obligation by a fresh arbitrary
normalization witness. A direct `lake env lean TargetMSpine.lean` initially saw
the stale imported `.olean`; rebuilding the changed source module resolved it,
so this was build ordering rather than a Lean representation failure.

Exact next mathematical action: add the cover generic-to-base-model morphism
to `CorrectedPreabelianTransferData`, replace
`coverNormalization_isNormalization` by
`SchemeNormalization.IsNormalizationOfIn`, and prove the concrete DVR model
using integrally closedness of `O_(v)` together with the affine normalization
comparison in `SchemeNormalization.lean`. Then use the actual source
normalization and the already-derived cover extension property to narrow the
Va3/Va6 transfer theorem further. R6 remains globally highest leverage after
this cycle.

Verification passed: targeted build of
`CorrectedPreabelianTransferSourceData`, `TargetMSpine`, and `R6Regression`
(8059 build jobs); direct Lean checks of `TargetMSpine.lean` and `R6Regression.lean`;
and downstream build of `TargetMAE3QuotientIndexedBridge` and `R7Regression`
(8142 jobs). `git diff --check` is clean. No completion or user-input marker
was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: normalization boundary eliminated)

A fresh global R1--R7 rescan was performed after the target normalization edge
closed. R6 remained highest leverage because `Va3Lemma623TransferTheorem` is
still the direct unresolved input to `TargetMSpine`. R2A has a production edge
but does not discharge this premise; R1 is substantially larger; R3--R5 have no
shorter current supplier path; R7 is downstream verification.

Mathematical progress: the remaining source-side arbitrary normalization
predicate has been eliminated. `ModelGeometryBoundary` no longer contains any
`IsNormalizationOfIn` field. `CorrectedPreabelianTransferData` now carries the
actual morphism from the cover generic Shimura variety to `baseModel`, with
quasi-compactness and quasi-separatedness, and
`coverNormalization_isNormalization` is the concrete
`SchemeNormalization.IsNormalizationOfIn` proposition. Together with the
previous cycle, both source and target normalization clauses on the Target-M
production path now refer to Mathlib's constructed relative normalization.

New mathematics supporting nonvacuity was proved in
`SchemeNormalization.lean`: for an integrally closed domain `A`, the affine
normalization morphism of `Spec A` in `Spec Frac(A)` is an isomorphism, and the
identity of `Spec A` is therefore the actual relative normalization. The proof
uses `integralClosure A (Frac A) = A`, constructs the induced bijectivity of the
normalization algebra map, and transports the existing affine-normalization
comparison. `genericInclusionMap` then packages the actual generic-point map
with QC/QS proofs. This proves the concrete DVR model's source normalization
without an artificial witness.

Production consequences: `withVasiuProEtale` preserves the actual source
normalization data definitionally; `coverNormalization_isIntegralHom` derives
that the source cover normalization is an actual integral morphism; and
`R6Regression` verifies this consequence. There are now no references to
`ModelGeometryBoundary.IsNormalizationOfIn` or assignments of an arbitrary
normalization predicate anywhere in the Lean source.

Exact current production frontier: construct `Va3Lemma623TransferTheorem D`.
Its source includes an actual relative normalization and concrete ICM with EP;
its target conclusion produces an actual relative normalization and concrete
ICM. The only caller-chosen predicate remaining in `ModelGeometryBoundary` is
`IsProEtaleCover`; the repository already has the actual finite-etale-tower
carrier `ProEtale.IsVasiuProEtaleCover` and a separate
`withVasiuProEtale` production endpoint. After that predicate is removed, the
genuine Va3/Va6 source theorem remaining is the derived-isogeny argument that
produces the open-and-closed component and transfers the extension property
and generic-fibre identification to the target normalization.

Failed approaches / constraints worth remembering: specializing
`specGenericMorphism O (FractionRing O)` directly at `O = O_(v)` selected
Mathlib's special `AtPrime`-to-fraction-field algebra instance, while
`ICMGeometry.genericInclusion` was defined generically using the canonical Ore
localization algebra. These proposition types are mathematically equal but not
definitionally identical. The successful representation proves QC/QS and the
normalization theorem for generic `O`, bundles `ICMGeometry.genericInclusion`
there, and only then specializes to `O_(v)`. Do not reopen this as a direct
specialized instance-coercion proof.

Exact next mathematical action: perform the required fresh global rescan after
this major edge; absent a newly shorter frontier, remove
`ModelGeometryBoundary.IsProEtaleCover` by making the production carrier use
`ProEtale.IsVasiuProEtaleCover` directly, eliminate the now-redundant
`withVasiuProEtale` retyping path, and keep the actual finite-level
factorization/surjectivity content visible in `TargetMSpine`. Then reassess the
remaining Va3/Va6 EP-transfer theorem as the genuine R6 source boundary. R6
remains globally highest leverage for this completed cycle.

Verification passed: direct Lean checks of `SchemeNormalization.lean` and
`CorrectedPreabelianTransferSourceData.lean`; and a downstream build of
`SchemeNormalization`, `CorrectedPreabelianTransferSourceData`, `TargetMSpine`,
`R6Regression`, `R7Regression`, and `TargetMAE3QuotientIndexedBridge` (8143
jobs). `git diff --check` is clean. No completion or user-input marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, raw entry overlap compatibility)

Mathematical progress made: added and checked
`QuotientIndexedTwoChartReducedDiagram.restrictAlgHom_ambientToLeft_eq_ambientToRight_entry`
in `RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.
This theorem packages the already-proved left and right quotient restriction
entry calculations into the raw equality
`D.restrictLeftAlgHom (ambientToLeft (entry i j)) =
 D.restrictRightAlgHom (ambientToRight (entry i j))`
for every represented global matrix coordinate entry.  The coordinate module
still retains the checked abstract localization theorem
`GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval_eq`; an attempted
extra pointwise wrapper was removed because it did not help the integration.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
active frontier.  Its entrywise prerequisite is now a named checked theorem,
and its polynomial prerequisite remains the checked
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`.
The missing step is still the all-coordinate determinant-localization/extension
from these checked entry or polynomial equalities to arbitrary
`GeneralLinearCoordinate.Coordinate G.Index R`.

Failed approaches worth remembering: tried an opaque local-map
`AmbientChartCompatibility` proof using local ring maps `u` and `v` plus a
pointwise wrapper `coordinate_ext_apply_at`; it still did not return after
about 60 seconds and was removed.  Tried the entrywise route with local
`AlgHom`s `f` and `g`, applying `GeneralLinearCoordinate.algHom_ext_entry` and
the checked entry lemmas inside the full `AmbientChartCompatibility` theorem;
that also did not return after about 60 seconds and was removed.  The smaller
raw entry theorem itself checks, so the stall is specifically in converting
that entrywise equality into all-coordinate chart compatibility in the heavy
reduced context.

Exact next mathematical action: prove the all-coordinate extension in a small
abstract theorem whose conclusion is equality of two abstract `R`-algebra maps
from `GeneralLinearCoordinate.Coordinate G.Index R`, using only a hypothesis
`∀ i j, f (entry i j) = g (entry i j)`.  This should be placed outside the
reduced namespace (or in `GeneralLinearCoordinate` if universe/typeclass
parameters remain clean), and then AE3 should instantiate it with the raw entry
theorem already checked.  The key is that the abstract theorem should return
`f = g`; the reduced proof can then use one explicit `change` from
`AmbientChartCompatibility` to the application of that equality.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, abstract two-eval localization lemma)

Mathematical progress made: added and checked
`GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval_eq` in
`RequestProject/Concrete/GeneralLinearCoordinate.lean`.  This is the abstract
determinant-localization extension step with separately named left and right
polynomial evaluations: for two `k`-algebra maps out of `k[GL_n]`, agreement of
their polynomial-coordinate evaluations after an explicit equality
`leftEval = rightEval` implies equality on every localized coordinate.  This
keeps the localization theorem independent of the reduced AE3 overlap context.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
active frontier.  The source mathematics already proved in the reduced context
is polynomial-coordinate agreement
`leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval`; the missing Lean
bridge is still the final determinant-localization instantiation from that
polynomial agreement to all elements of
`GeneralLinearCoordinate.Coordinate G.Index R`.

Failed approaches worth remembering: instantiating the new two-eval theorem
directly in the reduced AE3 namespace with the raw `AlgHom` composites and
right hypothesis `(fun p => rfl)` did not return after about 90 seconds.  Naming
left/right `AlgHom` composites and using the same two-eval theorem also did not
return.  A direct `coordinate_ext_apply` proof on the named composites, with a
local `change` to the already-proved polynomial compatibility theorem, also did
not return.  Factoring that local polynomial agreement into a separate named
theorem over the named composites still did not return.  These attempted AE3
proof blocks were removed; the file is back at the last checked frontier plus
the checked low-dependency coordinate lemma.

Exact next mathematical action: avoid exposing the reduced overlap composites
inside the final localization theorem target at all.  Prove a specialized
abstract lemma outside the reduced namespace whose *hypothesis already is*
`∀ p, u (algebraMap _ _ p) = v (algebraMap _ _ p)` for two abstract ring maps,
and whose conclusion is `∀ a, u a = v a`; then instantiate it only after first
building a theorem whose statement is the raw reduced polynomial compatibility
already checked by
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`, without
introducing named right polynomial evaluation or named composites in that
statement.  If that still stalls, the next prerequisite is a custom
`IsLocalization.ringHom_ext` application where the two maps are passed as
opaque parameters to a small theorem, and the reduced proof supplies only the
polynomial-source equality.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, named composite integration)

Mathematical progress made: retained the checked localization lemmas
`GeneralLinearCoordinate.away_ext_apply` and
`GeneralLinearCoordinate.coordinate_ext_apply`, rebuilt the targeted coordinate
module with `lake build RequestProject.Concrete.GeneralLinearCoordinate`, and
added checked named reduced-overlap composite ring homomorphisms in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`:
`leftOverlapCompositeRingHom` and `rightOverlapCompositeRingHom`.  These fix the
two maps from `GeneralLinearCoordinate.Coordinate G.Index R` to
`D.overlapGroup.Coord` that must be compared to discharge
`AmbientChartCompatibility`.  The reduced file now imports
`RequestProject.Concrete.GeneralLinearCoordinate` directly so downstream uses of
the coordinate-localization theorem are source-visible after the coordinate
module is built.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  The missing integration lemma is now sharply:
prove that the named maps `leftOverlapCompositeRingHom` and
`rightOverlapCompositeRingHom` agree on all coordinates, using the already
checked polynomial-numerator equality
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply` and the
already checked localization theorem `GeneralLinearCoordinate.coordinate_ext_apply`.

Failed approaches worth remembering: the first named-map chain was tried with a
separate polynomial wrapper theorem
`leftOverlapCompositeRingHom_eq_rightOverlapCompositeRingHom_matrixPolynomial`.
Both a direct `exact` wrapper and an explicit `change` wrapper failed to return
and were removed.  A theorem
`leftOverlapCompositeRingHom_eq_rightOverlapCompositeRingHom` using
`coordinate_ext_apply` with all parameters explicit and a `simpa only
[leftOverlapCompositeRingHom, rightOverlapCompositeRingHom, RingHom.comp_apply]`
polynomial hypothesis also failed to return after the coordinate module was
rebuilt, and was removed.  Rfl application lemmas for the named composites also
failed to return and were removed.  Do not retry these exact theorem shapes.
The named composite definitions themselves check, so the remaining problem is
not defining the maps but proving/reusing polynomial equality in their named
form without forcing expensive definitional conversion in `D.overlapGroup.Coord`.

Exact next mathematical action: avoid restating the polynomial equality under
named composite applications.  Instead, prove a variant of the coordinate
localization extension theorem whose hypothesis is already in the original AE3
polynomial-composite shape, or add a low-dependency theorem in
`GeneralLinearCoordinate` that accepts two maps together with a separately
specified evaluation function for the polynomial subalgebra and does not require
Lean to convert named-map applications inside the reduced codomain.  Then
instantiate that theorem directly with
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply` and only
unfold the named composites at the final `AmbientChartCompatibility` goal if
necessary.

Targeted Lean verification completed this invocation:
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, eval-based localization variant)

Mathematical progress made: added and checked
`GeneralLinearCoordinate.coordinate_ext_apply_of_eval` in
`RequestProject/Concrete/GeneralLinearCoordinate.lean`.  This is a
low-dependency localization theorem for `k[GL_n]`: if two ring maps out of the
represented `GL` coordinate algebra agree with a common explicitly supplied
polynomial-coordinate evaluation function on the polynomial subalgebra, then
they agree on every localized coordinate.  It strengthens the previously added
`coordinate_ext_apply` interface in exactly the direction needed for the AE3
reduced-overlap proof, because one can choose the left polynomial composite as
the common evaluation and use the already checked polynomial compatibility for
the right composite.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  Verified ingredients now include the entry
restriction lemmas, the full polynomial-numerator compatibility theorem
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`, the
named reduced-overlap composites `leftOverlapCompositeRingHom` and
`rightOverlapCompositeRingHom`, and the coordinate localization lemmas
`coordinate_ext_apply` / `coordinate_ext_apply_of_eval`.

Failed approaches worth remembering: after `coordinate_ext_apply_of_eval` was
built into `RequestProject.Concrete.GeneralLinearCoordinate`, a reduced AE3
instantiation was attempted with
`eval p := D.restrictLeftAlgHom (... (ambientToLeft ... (algebraMap _ _ p)))`,
left hypothesis by `rfl`, and right hypothesis by
`(restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply ... p).symm`.
Even this evaluation-function instantiation did not return after roughly 90
seconds and was removed.  Do not retry this exact theorem shape unchanged.  The
failure is now narrowed further: the low-dependency localization mathematics is
checked, but any theorem in the full reduced AE3 namespace that asks Lean to
elaborate the two coordinate maps into `D.overlapGroup.Coord` during the
localization-extension step still falls into non-returning elaboration.

Exact next mathematical action: move the remaining integration out of the full
`QuotientIndexedTwoChartReducedDiagram` parameter soup.  Create a tiny local
section/theorem, preferably in the reduced file but before the heavy theorem,
with abstract parameters `C`, `B`, two fixed ring homs
`u v : GeneralLinearCoordinate.Coordinate G.Index R ->+* B`, an explicit
`eval : GeneralLinearCoordinate.MatrixPolynomial G.Index R -> B`, and hypotheses
`hu`/`hv` as in `coordinate_ext_apply_of_eval`.  Prove the all-coordinate
conclusion there and check it.  Then instantiate that abstract theorem in AE3 in
two smaller steps: first bind the two concrete ring homs and `eval` as local
definitions/abbreviations that have already checked, then prove only the two
hypotheses.  The goal is to keep the localization theorem application from
seeing the entire reduced diagram expression at once.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, left polynomial eval split)

Mathematical progress made: added and checked a named left polynomial evaluation
function in `RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`:
`leftOverlapPolynomialEval`, together with the checked definitional lemma
`leftOverlapCompositeRingHom_algebraMap_eq_leftOverlapPolynomialEval`.  This
successfully performs the first half of the smaller AE3 instantiation plan: the
left named overlap composite on polynomial coordinates is now related to a fixed
polynomial evaluation function without forcing Lean through the full
`AmbientChartCompatibility` statement.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  The next missing sublemma is the right-side
polynomial hypothesis:
`rightOverlapCompositeRingHom ... (algebraMap _ _ p) = leftOverlapPolynomialEval ... p`.
Once that is proved in a checking form, the already checked
`GeneralLinearCoordinate.coordinate_ext_apply_of_eval` can be applied to get all
localized coordinates, and then the final `AmbientChartCompatibility` proof
should be a short unfolding/change step.

Failed approaches worth remembering: two right-side polynomial hypothesis
shapes were attempted and removed after non-returning Lean checks.  The first
used one large `change` to rewrite the named right composite and named left eval
to the original polynomial compatibility theorem.  The second used a `calc`
chain with two `rfl` definitional steps around
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply.symm`.
Both failed to return.  Do not retry these exact right-side theorem scripts
unchanged.  The left-side definitional theorem checked quickly, so the problem
is specifically connecting the named right composite to the already proved
polynomial equality without expensive conversion in the reduced codomain.

Exact next mathematical action: make the right polynomial evaluation function
explicit too, analogous to `leftOverlapPolynomialEval`, and prove a theorem that
`rightOverlapCompositeRingHom` on polynomial coordinates is definitionally equal
to that right eval.  Then prove equality of the two polynomial evaluation
functions, not of named composite applications, using the existing
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`.  This
should avoid asking Lean to unfold both ring homs inside one theorem statement.
If the right-eval equality still does not return, isolate it further by proving
it first only for matrix-coordinate entries, then extending to all polynomial
coordinates by the already checked `MvPolynomial.induction_on` pattern.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, right polynomial eval split)

Mathematical progress made: added and checked the right polynomial evaluation
function `rightOverlapPolynomialEval` in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`, and proved
`leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval`.  This proves, in a
checking form, that the left and right polynomial-coordinate evaluation
functions agree before localization, without mentioning the named right
composite ring-hom application in the theorem statement.  This is the successful
split of the polynomial compatibility theorem into named left/right polynomial
evaluation functions.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  The verified prerequisites now include:
- `leftOverlapCompositeRingHom` / `rightOverlapCompositeRingHom` as fixed maps;
- `leftOverlapPolynomialEval` / `rightOverlapPolynomialEval` as fixed polynomial
  evaluations;
- `leftOverlapCompositeRingHom_algebraMap_eq_leftOverlapPolynomialEval`;
- `leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval`;
- `GeneralLinearCoordinate.coordinate_ext_apply_of_eval`.
The remaining missing piece is still relating the right named composite on
polynomial-coordinate inputs to `rightOverlapPolynomialEval` in a form that Lean
checks.

Failed approaches worth remembering: the direct theorem
`rightOverlapCompositeRingHom_algebraMap_eq_rightOverlapPolynomialEval` with
proof `rfl` did not return.  An even smaller entry-level theorem for
`MvPolynomial.X pq` with proof `rfl` also did not return.  Recasting the named
right composite with `RingHom.copy` made the definition itself fail with a
deterministic `isDefEq` timeout at 1,000,000 heartbeats.  Do not retry these
exact methods.  The right polynomial evaluation definition checks, and equality
of left/right polynomial evaluations checks; the blocker is specifically theorem
statements that expose `rightOverlapCompositeRingHom ... (algebraMap _ _ p)`.

Exact next mathematical action: avoid the named right composite application in
hypotheses entirely.  Try applying `GeneralLinearCoordinate.coordinate_ext_apply_of_eval`
with the original right composite expression directly as `v`, but with `eval :=
rightOverlapPolynomialEval`; use the left polynomial evaluation equality plus
left composite lemma for `u`, and make the right hypothesis definitionally `rfl`
against the original expression rather than through `rightOverlapCompositeRingHom`.
If that still does not return, introduce a separate right-side map definition
whose body is not `RingHom.comp` but is constructed from the same `AlgHom`
composite at the `AlgHom` level and only coerced to `RingHom` at the final
localization theorem application.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, original right composite attempt)

Mathematical progress made: no new retained theorem beyond the previous checked
right/left polynomial evaluation split.  The retained files still verify with
`leftOverlapPolynomialEval`, `rightOverlapPolynomialEval`, and
`leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval` in place.  This
invocation tested the next integration strategy from the previous checkpoint.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  The missing sublemma is still a checking bridge
from the right concrete overlap composite on polynomial-coordinate inputs to the
right polynomial evaluation function, or an equivalent localization proof that
avoids needing that bridge as a separate theorem.

Failed approaches worth remembering: tried an all-coordinate theorem comparing
`leftOverlapCompositeRingHom` directly to the original right composite expression
`((D.restrictRightAlgHom ...).toRingHom.comp (ambientToRight ...).toRingHom)` and
applying `GeneralLinearCoordinate.coordinate_ext_apply_of_eval` with
`eval := rightOverlapPolynomialEval`.  The left polynomial hypothesis used
`leftOverlapCompositeRingHom_algebraMap_eq_leftOverlapPolynomialEval` followed
by `leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval`; the right
hypothesis was intended to be `rfl` against the original composite expression.
This still did not return after roughly 90 seconds and was removed.  Do not
retry this exact original-right-composite theorem unchanged.

Exact next mathematical action: change the representation of the right-side map
used for localization extension.  Define a right-side `AlgHom` composite (not a
`RingHom.comp`) with codomain `D.overlapGroup.Coord`, and try applying a new
`GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval` theorem for
`AlgHom`s over `R`.  The hope is that the algebra-hom composite keeps the
right polynomial restriction closer to the existing `ambientToRight` /
`restrictRightAlgHom` expressions and avoids the expensive `RingHom.comp`
application conversion.  First prove the low-dependency `AlgHom` variant in
`GeneralLinearCoordinate.lean`, build that module, then instantiate only the
right polynomial hypothesis in AE3.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, AlgHom localization variant)

Mathematical progress made: added and checked
`GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval` in
`RequestProject/Concrete/GeneralLinearCoordinate.lean`, and rebuilt the targeted
coordinate module.  This is the `AlgHom`-level analogue of the checked
ring-hom localization extension theorem: two `k`-algebra maps out of
`k[GL_n]` agree on all localized coordinates if they agree with a common
polynomial-coordinate evaluation on the polynomial subalgebra.

Exact current theorem/frontier: `QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility`
remains the active frontier.  The new verified low-dependency tool is available,
but the reduced AE3 instantiation is still not checked.

Failed approaches worth remembering: tried proving `ambientChartCompatibility`
by applying `coordinate_algHom_ext_apply_of_eval` directly to the two `AlgHom`
composites `(D.restrictLeftAlgHom ...).comp (ambientToLeft ...)` and
`(D.restrictRightAlgHom ...).comp (ambientToRight ...)`, with
`eval := rightOverlapPolynomialEval`.  The left polynomial hypothesis used
`leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval`; the right hypothesis
was `rfl`.  This still did not return after roughly 90 seconds and was removed.
Do not retry this exact direct `AlgHom`-composite theorem unchanged.

Exact next mathematical action: stop trying to instantiate the localization
extension theorem in the full reduced namespace.  Move the final localization
step into a small specialized theorem outside the `QuotientIndexedTwoChartReducedDiagram`
namespace that has only abstract parameters:
`B`, `[CommSemiring B]`, `[Algebra R B]`, two `R`-algebra maps
`u v : GeneralLinearCoordinate.Coordinate G.Index R ->ₐ[R] B`, two polynomial
evaluations `lu rv : GeneralLinearCoordinate.MatrixPolynomial G.Index R -> B`,
and hypotheses `hu : ∀ p, u (algebraMap _ _ p) = lu p`,
`hpoly : ∀ p, lu p = rv p`, `hv : ∀ p, v (algebraMap _ _ p) = rv p`.
Prove `∀ a, u a = v a` there using `coordinate_algHom_ext_apply_of_eval`.
Then try instantiating only this abstract theorem in AE3.  This separates the
localization application from all reduced-overlap definitions and leaves only
three polynomial hypotheses to solve in the heavy context.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, abstract two-eval localization lemma)

Mathematical progress made: added and checked
`GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval_eq` in
`RequestProject/Concrete/GeneralLinearCoordinate.lean`.  This is the abstract
determinant-localization extension step with separately named left and right
polynomial evaluations: for two `k`-algebra maps out of `k[GL_n]`, agreement of
their polynomial-coordinate evaluations after an explicit equality
`leftEval = rightEval` implies equality on every localized coordinate.  This
keeps the localization theorem independent of the reduced AE3 overlap context.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
active frontier.  The source mathematics already proved in the reduced context
is polynomial-coordinate agreement
`leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval`; the missing Lean
bridge is still the final determinant-localization instantiation from that
polynomial agreement to all elements of
`GeneralLinearCoordinate.Coordinate G.Index R`.

Failed approaches worth remembering: instantiating the new two-eval theorem
directly in the reduced AE3 namespace with the raw `AlgHom` composites and
right hypothesis `(fun p => rfl)` did not return after about 90 seconds.  Naming
left/right `AlgHom` composites and using the same two-eval theorem also did not
return.  A direct `coordinate_ext_apply` proof on the named composites, with a
local `change` to the already-proved polynomial compatibility theorem, also did
not return.  Factoring that local polynomial agreement into a separate named
theorem over the named composites still did not return.  These attempted AE3
proof blocks were removed; the file is back at the last checked frontier plus
the checked low-dependency coordinate lemma.

Exact next mathematical action: avoid exposing the reduced overlap composites
inside the final localization theorem target at all.  Prove a specialized
abstract lemma outside the reduced namespace whose hypothesis already is
`∀ p, u (algebraMap _ _ p) = v (algebraMap _ _ p)` for two abstract ring maps,
and whose conclusion is `∀ a, u a = v a`; then instantiate it only after first
building a theorem whose statement is the raw reduced polynomial compatibility
already checked by
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`, without
introducing named right polynomial evaluation or named composites in that
statement.  If that still stalls, the next prerequisite is a custom
`IsLocalization.ringHom_ext` application where the two maps are passed as
opaque parameters to a small theorem, and the reduced proof supplies only the
polynomial-source equality.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, raw entry overlap compatibility)

Mathematical progress made: added and checked
`QuotientIndexedTwoChartReducedDiagram.restrictAlgHom_ambientToLeft_eq_ambientToRight_entry`
in `RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.
This theorem packages the already-proved left and right quotient restriction
entry calculations into the raw equality
`D.restrictLeftAlgHom (ambientToLeft (entry i j)) =
 D.restrictRightAlgHom (ambientToRight (entry i j))`
for every represented global matrix coordinate entry.  The coordinate module
still retains the checked abstract localization theorem
`GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval_eq`; an attempted
extra pointwise wrapper was removed because it did not help the integration.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
active frontier.  Its entrywise prerequisite is now a named checked theorem,
and its polynomial prerequisite remains the checked
`restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`.
The missing step is still the all-coordinate determinant-localization/extension
from these checked entry or polynomial equalities to arbitrary
`GeneralLinearCoordinate.Coordinate G.Index R`.

Failed approaches worth remembering: tried an opaque local-map
`AmbientChartCompatibility` proof using local ring maps `u` and `v` plus a
pointwise wrapper `coordinate_ext_apply_at`; it still did not return after
about 60 seconds and was removed.  Tried the entrywise route with local
`AlgHom`s `f` and `g`, applying `GeneralLinearCoordinate.algHom_ext_entry` and
the checked entry lemmas inside the full `AmbientChartCompatibility` theorem;
that also did not return after about 60 seconds and was removed.  The smaller
raw entry theorem itself checks, so the stall is specifically in converting
that entrywise equality into all-coordinate chart compatibility in the heavy
reduced context.

Exact next mathematical action: prove the all-coordinate extension in a small
abstract theorem whose conclusion is equality of two abstract `R`-algebra maps
from `GeneralLinearCoordinate.Coordinate G.Index R`, using only a hypothesis
`∀ i j, f (entry i j) = g (entry i j)`.  This should be placed outside the
reduced namespace (or in `GeneralLinearCoordinate` if universe/typeclass
parameters remain clean), and then AE3 should instantiate it with the raw entry
theorem already checked.  The key is that the abstract theorem should return
`f = g`; the reduced proof can then use one explicit `change` from
`AmbientChartCompatibility` to the application of that equality.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`
(checks with only pre-existing linter warnings in the latter).  No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, abstract entrywise AlgHom extension)

Mathematical progress made: added and checked
`generalLinearCoordinateAlgHom_eq_of_entry` in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.  This is
an abstract theorem outside the quotient-overlap namespaces: two abstract
`R`-algebra maps out of the represented `GL` coordinate algebra are equal if
they agree on every matrix-coordinate entry.  It packages
`GeneralLinearCoordinate.algHom_ext_entry` in a way that keeps the source and
target maps opaque for later reduced-overlap applications.  The previously
checked raw reduced entry theorem
`restrictAlgHom_ambientToLeft_eq_ambientToRight_entry` remains in place.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` is still the
frontier.  The available checked prerequisites are now:
1. abstract all-coordinate map equality from entrywise equality,
   `generalLinearCoordinateAlgHom_eq_of_entry`;
2. raw reduced entry equality,
   `restrictAlgHom_ambientToLeft_eq_ambientToRight_entry`;
3. raw polynomial equality,
   `restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply`.
The missing Lean step is the reduced instantiation that turns these into the
pointwise `AmbientChartCompatibility` proposition without sending elaboration
into the same non-returning composite-map reduction.

Failed approaches worth remembering: tried using the new abstract entrywise
lemma directly inside `ambientChartCompatibility` with local opaque `AlgHom`s
`f` and `g`; it still did not return after about 60 seconds and was removed.
Then tried naming left/right reduced overlap `AlgHom` composites and proving
`leftOverlapCompositeAlgHom = rightOverlapCompositeAlgHom` via the abstract
entrywise lemma and the raw entry theorem; this also did not return after about
60 seconds and was removed.  The abstract lemma itself checks quickly, so the
stall is still specifically the reduced instantiation/conversion of the overlap
composites, not the general `GL` extensionality theorem.

Exact next mathematical action: isolate the reduced instantiation even further
by proving a theorem whose parameters are two already-given abstract
`R`-algebra maps `f g : GeneralLinearCoordinate.Coordinate G.Index R ->ₐ[R]
D.overlapGroup.Coord` plus hypotheses identifying their values with the raw
left/right overlap composites only on entries, not by definitional unfolding.
First prove `f = g` from the entry hypotheses abstractly; then separately choose
`f` and `g` as the actual composites only at the final pointwise goal.  Avoid
local `dsimp`/`change` over the composite definitions inside the extensionality
call; that reduction is the repeated stall.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`.
No `.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, authoritative: reductivity supplies Hodge flatness)

Fresh global R1--R7 rescan was required after the preceding same-closure edge.
R6 remains the genuine Va3 Lemma 6.2.3 / Va6 Proposition 2.4.3 source boundary:
the normalization, pro-etale, and ICM conclusions cannot be constructed from
the present carrier.  R3 is not a supplier into `TargetMSpine`; R1, R4, and R5
have larger source-construction cones.  R2A remained the highest-leverage ready
branch because a standard mathematical property missing from the local
definition of reductivity could be restored and used immediately in its
production bridge.

Mathematical progress: `SplitReductiveDatum` now includes the actual flatness
property `Module.Flat k G.Coord`, restoring this part of the standard SGA 3
meaning of a reductive group scheme.  `AffineGroupHopf.IsReductive.isFlat`
exposes it.  Every existing concrete constructor proves the clause: split tori
by induction from Laurent-polynomial and tensor-product flatness; `G_m`
directly; a form of the trivial group by showing its surjective structure map
is an algebra isomorphism using the Hopf counit; transport by linear
equivalence; and scalar extension by flat base change.

Production consequence: `ofQuotientIndexedSameGenericFibre`,
`ofQuotientIndexedCompatibleGenericFibre`, and
`ofQuotientIndexedGenericFibreToHodgeGroup` now derive Hodge-model flatness from
`coverIntegralModel.modelReductive.isFlat`.  They no longer take flatness as a
caller input.  The temporary injectivity-based attachment was removed as
unnecessary, so injectivity into the generic fibre is no longer a Target-M
assumption.

Exact current production frontier: R2A requires precisely (1) a represented
closed immersion from the Hodge integral model into `X.integralAmbientGroup`,
(2) an isomorphism from `X.descendedGroup.baseChange Q` to the rational Hodge
`coverGroup`, and (3) commutativity in the rational ambient group.  Flatness of
both models, equality of generic Hopf ideals, equality of integral closure
kernels, and the integral comparison isomorphism are derived.

Failed approaches worth remembering: root-subgroup generation without
flatness does not itself prove coordinate flatness; constructing an
intersection of Hopf kernels is circular because the needed coideal exactness
uses flatness.  `SymplecticEmbeddingContext.f` is only a rational point-group
map and cannot yield a represented morphism without natural algebra-valued
point data.  R6's normalization library cannot instantiate the transfer
because its carrier lacks the required generic scheme morphism.

Exact next mathematical action: formalize the source's represented Hodge
embedding into integral `GL(L)` (or define the Hodge model as that schematic
closure), identify the AE.3 rational generic fibre with `coverGroup`, and prove
the ambient triangle; then apply
`ofQuotientIndexedGenericFibreToHodgeGroup`.  This branch remains globally
highest leverage for the completed subedge, but the next invocation must
rescan because the remaining comparison is source-specific.

Verification: direct Lean checks passed for `ReductiveGroupScheme.lean`,
`SplitReductiveBaseChange.lean`, and
`TargetMAE3QuotientIndexedBridge.lean`; the targeted build of
`TargetMAE3QuotientIndexedBridge`, `TargetMSpine`, and `R2ARegression` completed
successfully.  The production attachment constructors use only `propext`,
`Classical.choice`, and `Quot.sound`.  No completion or user-input marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, reductivity now supplies Hodge flatness)

Fresh global Target-M frontier rescan: the preceding cycle closed the
same-integral-closure reduction, so R1--R7 were compared again.  R6 remains
the genuine Va3 Lemma 6.2.3 / Va6 Proposition 2.4.3 transfer boundary: the
normalization, pro-etale, and integral-canonical-model conclusions cannot be
constructed from the current carrier without that source theorem.  R3 does
not supply a premise of `TargetMSpine`; R1, R4, and R5 have substantially
larger source-construction cones.  R2A therefore remained the highest-leverage
ready branch because it had a direct production edge and one internally
repairable mathematical defect.

Mathematical progress made:

* `RequestProject/Concrete/ReductiveGroupScheme.lean` now restores flatness to
  `SplitReductiveDatum`.  The previous root-generation-only definition was
  explicitly weaker than the standard SGA 3 notion and could not justify the
  fundamental theorem that a reductive group scheme is flat over its base.
  The new field is the actual property `Module.Flat k G.Coord`, and
  `AffineGroupHopf.IsReductive.isFlat` exposes it.
* Flatness is proved for every existing concrete constructor rather than
  postulated at its use sites: split tori by induction using flatness of
  Laurent polynomial rings and tensor products; `G_m` directly; forms of the
  trivial group by proving the surjective structure map is an algebra
  isomorphism using the Hopf counit; transport by linear equivalence; and
  scalar extension by base-change stability.
* Consequently the three production constructors
  `ofQuotientIndexedSameGenericFibre`,
  `ofQuotientIndexedCompatibleGenericFibre`, and
  `ofQuotientIndexedGenericFibreToHodgeGroup` no longer accept Hodge-model
  flatness.  They derive it from
  `I.data.hodgeCover.coverIntegralModel.modelReductive.isFlat`.
* The temporary injectivity-based constructor is removed: injectivity of the
  coordinate algebra into its generic fibre is no longer a Target-M premise.
  This removes a genuine mathematical assumption rather than renaming it.

Exact current production frontier: R2A now requires only the source-specific
represented comparison diagram:

1. a represented closed immersion from the Hodge integral model into
   `X.integralAmbientGroup`;
2. an isomorphism from `X.descendedGroup.baseChange Q` to the rational Hodge
   `coverGroup`; and
3. commutativity of these maps in the rational ambient group.

Flatness of both integral models, equality of generic Hopf ideals, equality of
integral schematic-closure kernels, and the final integral comparison
isomorphism are all derived in the production chain.

Failed approaches / constraints worth remembering: root-subgroup generation
alone does not prove coordinate flatness; attempting to recover injectivity by
intersecting Hopf kernels is circular because the required coideal/exactness
step itself needs flatness.  The rational point-group map in
`SymplecticEmbeddingContext` is still not a represented morphism and cannot be
promoted to one without natural algebra-valued-point data.  The R6 source
theorem also cannot be replaced by the existing normalization library because
the transfer carrier does not yet contain the generic scheme morphism from
which its target normalization could be constructed.

Exact next mathematical action: formalize the source's represented Hodge
embedding into the integral `GL(L)` ambient (or supply it by constructing the
Hodge model as that schematic closure), then identify the AE.3 rational
generic fibre with `coverGroup` and prove the ambient triangle.  Apply
`ofQuotientIndexedGenericFibreToHodgeGroup`; no separate flatness or
generic-injectivity proof is now needed.

This branch remains globally highest leverage for the completed subedge.  On
the next invocation rescan again: its remaining obstruction is now entirely
the source-specific represented Hodge/AE.3 comparison, so R6 should be chosen
instead if a bounded internal premise of the transfer theorem becomes
available.

Verification completed:
`lake env lean RequestProject/Concrete/ReductiveGroupScheme.lean`;
`lake build RequestProject.Concrete.SplitReductiveBaseChange`;
`lake env lean RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean`;
and the targeted production build
`lake build RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R2ARegression`.
The production constructors retain only `propext`, `Classical.choice`, and
`Quot.sound`.  No completion or user-input marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, flat generic-fibre uniqueness closes the integral-kernel subproblem)

Fresh global Target-M frontier rescan: R2A remains globally highest leverage,
but the selected cut is now strictly closer to the source than the previous
same-integral-kernel boundary.  R2A has the shortest visible production path
(`TargetMAE3QuotientIndexedBridge -> TargetMAE3Attachment -> TargetMSpine`) and
the missing comparison could be weakened by already formalized schematic-
closure mathematics.  R1 still requires the intended nontrivial Shimura datum,
good integral embedding, and Weil restriction; R3 imports the spine rather
than supplying a premise and retains large crystalline/base-change source
theorems; R4/R5 remain independent source programs without a shorter
production edge; R6 remains the genuine Va3 6.2.3/Va6 2.4.3 transfer plus
normalization/ICM semantics; R7 is downstream consumption.  None offered a
comparable important-assumption reduction at bounded proof cost.

Mathematical progress made:

* `RequestProject/Concrete/LocalizedIntegers.lean` now proves that the actual
  inclusion `IntLocalizedAt p hp -> Q` exhibits `Q` as the fraction field of
  `Z_(p)` (`instIsFractionRingIntLocalizedAtRat`).  The proof represents every
  rational number as a quotient of images of integers in `Z_(p)` and uses the
  already proved injectivity.  It also installs the missing integral-domain
  instance for `IntLocalizedAt` by proving that only nonzero integers are
  inverted.  These are the exact base hypotheses needed by the general flat
  schematic-closure uniqueness theorem.
* `IntegralQuotientIndexedAE3Data.descendedAffineGroupOverBase_isFlat` proves
  flatness of the descended group directly from `X.E.flat`, since its
  coordinate algebra is the constructed quotient-indexed equalizer.
  `descendedGroup_isFlat` transports this theorem to `Z_(p)` by base change.
  Thus flatness of the AE.3 integral model is no longer a source input.
* `AffineGroupHopf.Hom.quotientKer_flat_of_closedImmersion` proves that the
  quotient of an ambient coordinate algebra by the Hopf kernel of a closed
  immersion is flat whenever the closed subgroup is flat.  It uses the actual
  first-isomorphism bialgebra equivalence, not an assumed quotient
  identification.
* The bridge now defines the actual AE.3 ambient Hopf kernel and packages a
  common rational subgroup as `genericClosureData`.
* `TargetMAE3Attachment.ofQuotientIndexedSameGenericFibre` applies
  `GenericFibreSubgroupData.eq_contractedIdeal_of_flat` twice.  It derives
  equality of the two integral Hopf kernels from flatness and equality of
  their extended ideals on the common generic fibre, then invokes the proved
  same-kernel comparison.  Consequently the production route no longer asks
  for equality of integral schematic-closure ideals.

Exact current production frontier: supply an actual represented closed
immersion from
`I.data.hodgeCover.coverIntegralModel.model` into
`X.integralAmbientGroup`, prove the Hodge model flat over `Z_(p)`, and identify
the extensions to `Q` of the AE.3 and Hodge Hopf kernels with one common
rational Hopf ideal `J`.  Given exactly those source-shaped facts,
`ofQuotientIndexedSameGenericFibre` constructs the Target-M AE.3 attachment and
its comparison isomorphism.  Integral kernel equality and AE.3 flatness are
now theorems, not assumptions.

Failed approaches / constraints worth remembering:

* Mathlib's generic theorem transporting a fraction field through a
  localization requires an `IsScalarTower Z Z_(p) Q` whose scalar actions do
  not elaborate with Lean's special canonical integer scalar action.  A direct
  fraction-representation proof succeeds cleanly and should be retained.
* Making `genericClosureData` opaque (`def`) hid its base and ambient from
  typeclass search, causing flatness-instance timeouts/failures inside the
  uniqueness theorem.  It is intentionally an `abbrev`; this removes no
  mathematical condition.
* The current `AffineGroupHopf.IsReductive` is only a nonempty split-reductive
  datum and has no formal implication to `Module.Flat`.  Therefore
  `coverIntegralModel.modelReductive` cannot presently discharge Hodge-model
  flatness.  Do not silently infer it.
* The existing `SymplecticEmbeddingContext.f` remains only a rational
  point-group homomorphism, so it cannot define the required integral
  coordinate bialgebra map or generic Hopf-kernel equality.

Exact next mathematical action: extend (or refine) the actual Hodge/Siegel
production carrier with the source's integral symplectic closed immersion into
the same `GL(L)` ambient and a genuine smooth/flat theorem for that integral
model; then express the rational Hodge embedding and the AE.3 generic fibre as
the same represented closed subgroup of `GL(L)_Q`, proving the two `Ideal.map`
equalities required by `ofQuotientIndexedSameGenericFibre`.  This is now the
genuine source comparison boundary.  If constructing that represented Hodge
carrier proves too large after materially different attempts, rescan R6 rather
than reopening any closed ambient-effectivity or legacy common-base work.

This R2A branch remains globally highest leverage after the rescan: it removes
the final comparison assumption on a direct production edge, and the remaining
obstruction is source-specific represented Hodge mathematics, not an internal
AE.3 or generic Lean-engineering problem.

---
Invocation checkpoint - Target M continuation (2026-08-23, rational comparison now determines the common generic Hopf ideal)

Fresh global R1--R7 rescan: the previous invocation reached a genuine
represented-Hodge source boundary, so R2A was compared again with every
production frontier.  R1A/R1C still require nontrivial Deligne/Weil-
restriction constructions; R3 requires the Messing/crystalline base-change
cone and does not currently supply a premise of `TargetMSpine`; R4/R5 remain
larger source-construction programs; R6's next production deletion is the full
Va3 Lemma 6.2.3 / Va6 Proposition 2.4.3 normalization-transfer theorem; R7 is
the downstream consumer.  R2A remained highest leverage for this invocation
because right-exactness of tensor product and the already-carried Hodge
generic-fibre comparison could remove the common rational ideal and two
generic-ideal equalities at bounded proof cost on the direct
`TargetMAE3QuotientIndexedBridge -> TargetMSpine` path.

Target mathematical claim and source mathematics: two flat closed subgroup
models in one integral ambient which become the same subgroup on the rational
generic fibre are the same integral schematic closure.  The previous
checkpoint had formalized the flat-closure uniqueness half but still asked the
caller for a common rational Hopf ideal `J` and two `Ideal.map` equalities.  The
missing algebra is that for a surjective coordinate map, right-exactness gives
`ker(id tensor phi) = K * O(A_Q)`, while an isomorphism in a commuting generic-
fibre triangle identifies the two resulting kernels.

Mathematical progress made:

* `AffineGroupHopf.Hom.IsClosedImmersion.baseChange` proves that an affine-group
  closed immersion remains closed after arbitrary scalar extension.
* `AffineGroupHopf.Hom.ker_baseChange_of_isClosedImmersion` proves the exact
  kernel formula
  `ker(id tensor phi) = Ideal.map includeRight (ker phi)` using
  `Algebra.TensorProduct.lTensor_ker`.  This is a theorem of right-exactness,
  not a flatness assumption or a supplied kernel comparison.
* `AffineGroupHopf.Hom.ker_eq_of_comp_isomorphism` proves that if
  `theta : G -> H` is an isomorphism and `psi comp theta = phi` as maps into a
  common ambient group, then `ker(phi#) = ker(psi#)`.  The proof uses
  injectivity of the actual coordinate map of `theta`.
* Composition and inversion closure for actual affine-group isomorphisms are
  now explicit as `IsIsomorphism.comp` and `inv_isIsomorphism`.
* `TargetMAE3Attachment.ofQuotientIndexedCompatibleGenericFibre` constructs
  the common generic Hopf ideal as the kernel of the base-changed AE.3
  immersion, proves both former `Ideal.map` hypotheses from the two kernel
  theorems, and invokes flat schematic-closure uniqueness.  Thus `J` and both
  extension equalities are no longer production assumptions.
* `TargetMAE3Attachment.ofQuotientIndexedGenericFibreToHodgeGroup` uses the
  existing
  `coverIntegralModel.genericFibreComparison_isIso : model_Q ~= coverGroup`.
  Its caller supplies only the genuinely new rational identification
  `X.descendedGroup_Q ~= coverGroup`; the comparison with the Hodge model's
  generic fibre and its isomorphism proof are constructed by composition with
  the inverse of the existing comparison.

Exact current production frontier: R2A now requires precisely (1) a represented
closed immersion of the Hodge integral model into
`X.integralAmbientGroup`; (2) flatness of that Hodge integral model; (3) an
actual isomorphism from `X.descendedGroup.baseChange Q` to the already-carried
`I.data.hodgeCover.coverGroup`; and (4) commutativity of the resulting rational
generic-fibre comparison with the two ambient immersions.  These facts feed
`ofQuotientIndexedGenericFibreToHodgeGroup`, which constructs the integral
comparison isomorphism and the Target-M AE.3 attachment.  No common ideal,
generic ideal equality, integral kernel equality, or comparison between the
two integral groups is supplied by the caller.

Constraints / failed representations worth remembering:

* `coverIntegralModel.modelReductive` still cannot discharge flatness: the
  repository's `AffineGroupHopf.IsReductive` is only a nonempty
  `SplitReductiveDatum` and contains no formal smoothness/flatness consequence.
* `GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` is a predicate
  on the point-level lattice context and is not connected by an equality or
  represented immersion to `coverIntegralModel.model`.  It cannot currently
  construct the Hodge ambient map.
* `SymplecticEmbeddingContext.f` remains a homomorphism of rational point
  groups, not a morphism of represented affine groups.  The generic
  compatibility theorem cannot be extracted from it without formalizing the
  represented symplectic embedding.
* No flatness hypothesis is needed for the kernel-under-base-change formula:
  surjectivity and right-exactness suffice.  Do not replace this theorem with a
  flat-base-change assumption.

Exact next mathematical action: formalize the source's represented
symplectic embedding of the Hodge cover into `GSp(L,psi)`/the common `GL(L)`
over `Z_(p)`, with its rational base change, and connect the actual
`coverIntegralModel.model` to the resulting schematic closure.  This should
simultaneously supply the Hodge closed immersion, rational commutative diagram,
and (via the genuine reductive/smooth group-scheme theorem, not the current
weak predicate) Hodge flatness.  Independently identify the generic fibre of
the quotient-indexed AE.3 equalizer with `coverGroup`; then apply
`ofQuotientIndexedGenericFibreToHodgeGroup`.

R2A remains globally highest leverage after this rescan, but it has now
reached the genuine represented-Hodge carrier/source theorem.  On the next
invocation perform another global rescan before expanding that carrier; R6's
Va3/Va6 transfer supplier is the leading independent alternative if the
represented symplectic formalization cone is too large for incremental
mathematical progress.

---
Invocation checkpoint - Target M continuation (2026-08-23, Hodge flatness reduced to generic-fibre injectivity)

Fresh global Target-M rescan: the preceding cycle closed the generic-kernel
comparison and reached the represented-Hodge source boundary.  R6 was examined
in detail as the leading independent alternative; its production input is
already narrowed to the genuine Va3 Lemma 6.2.3 / Va6 Proposition 2.4.3
normalization and integral-canonical-model transfer theorem, with pro-etale,
normalization and ICM predicates unavailable in pinned Mathlib.  R3's current
Messing/UVE work is not a premise consumed by `TargetMSpine`; R1A/R1C and R4/R5
remain larger source construction cones.  R2A therefore remained the best
bounded production edge, but work stayed on a genuine algebraic premise rather
than adding represented-Hodge fields.

An attempted AE.3-side shortcut was ruled out by the actual types: the
quotient-indexed construction's internal generic object is localization at the
arbitrary DVR uniformizer `pi`, not fraction-field base change to `Q`, and
`IntegralQuotientIndexedAE3Data` contains no relation between that source group
and the spine's `coverGroup`.  There is therefore no existing theorem from
which `X.descendedGroup.baseChange Q ~= coverGroup` can be derived without the
missing source identification.

Target mathematical claim: for an algebra `A` over the domain `Z_(p)`,
injectivity of the canonical map `A -> Q tensor A` makes `A` torsion-free;
since `Z_(p)` is Dedekind, `A` is flat.  This is precisely the algebraic
flatness needed by uniqueness of schematic closure.

Mathematical progress made:

* `RequestProject/Concrete/LocalizedIntegers.lean` now proves and installs
  `instIsDedekindDomainIntLocalizedAt`: `Z_(p)` is Dedekind because a
  localization of the Dedekind domain `Z` at nonzero elements is Dedekind.
* `GenericFibreLocalization.isTorsionFree_of_incl_injective` proves that
  injectivity of `A -> K tensor_R A` for a fraction field `K` implies
  `Module.IsTorsionFree R A`.  If a nonzero `r` annihilates `a`, the existing
  localization theorem `one_tmul_eq_zero_iff` shows `1 tensor a = 0`, and
  injectivity gives `a = 0`.
* `TargetMAE3Attachment.ofQuotientIndexedGenericFibreToHodgeGroupOfInjective`
  replaces the former Hodge-model `IsFlat` input by injectivity of the actual
  canonical coordinate map
  `model.Coord -> Q tensor model.Coord`.  It derives torsion-freeness by the
  new theorem, obtains flatness from the Dedekind-domain instance, and then
  invokes the already proved rational-comparison/schematic-closure chain.

Exact current production frontier: the strongest source-shaped R2A constructor
now needs (1) a represented closed immersion of the Hodge integral model into
`X.integralAmbientGroup`; (2) injectivity of its canonical coordinate map to
the rational generic fibre, instead of flatness; (3) an isomorphism
`X.descendedGroup.baseChange Q -> I.data.hodgeCover.coverGroup`; and (4) the
commuting rational ambient diagram.  From these it constructs Hodge flatness,
the common rational Hopf ideal, equality of integral schematic closures, the
integral comparison isomorphism, and the Target-M AE.3 attachment.

Constraints worth remembering:

* The existing `IntegralModelAtP.genericFibreComparison_isIso` does not by
  itself imply injectivity of `model.Coord -> Q tensor model.Coord`: a module
  with base torsion can have the prescribed rational fibre.  Injectivity is
  exactly the torsion-freeness/separatedness content of being an integral
  schematic closure.
* The repository's weak `AffineGroupHopf.IsReductive = Nonempty
  SplitReductiveDatum` still has no smoothness or flatness theorem, so
  `modelReductive` cannot replace this argument.
* A quotient of a torsion-free ambient coordinate algebra need not be
  torsion-free.  Closed immersion into the integral `GL` ambient alone does
  not prove the new injectivity premise.
* Do not conflate the AE.3 `pi`-localization with the `Q` generic fibre without
  source data relating `O`, `pi`, `R ~= Z_(p)`, and `coverGroup`.

Exact next mathematical action: formalize the Hodge model as the represented
schematic/Zariski closure of the rational symplectic embedding in `GL(L)`.
The contraction construction then gives the closed immersion and canonical
generic-fibre injectivity (indeed torsion-freeness) on actual coordinate
algebras.  In parallel, supply the source identification of the quotient-
indexed AE.3 rational fibre with the existing `coverGroup` and prove the
ambient triangle.  Apply
`ofQuotientIndexedGenericFibreToHodgeGroupOfInjective`.

R2A remains globally highest leverage for this completed subedge.  It has now
reached a genuine represented schematic-closure/source-carrier theorem; the
next invocation must rescan before expanding that cone, with R6's external
Va3/Va6 transfer theorem still the leading independent frontier.

---
Invocation checkpoint - Target M continuation (2026-08-23, pointwise identified compatibility bridge)

Mathematical progress made: added and checked two reduced-context bridge
theorems in `RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`:
`ambientChartCompatibility_of_pointwise_identified_maps` and
`ambientChartCompatibility_of_entry_identified_maps`.  The first converts an
equality of two abstract maps into the overlap coordinate ring, together with
pointwise identifications with the left/right reduced chart composites, into the
`AmbientChartCompatibility` predicate.  The second derives that abstract map
equality from the checked raw entry theorem
`restrictAlgHom_ambientToLeft_eq_ambientToRight_entry`, using
`generalLinearCoordinateAlgHom_eq_of_entry`, again without unfolding the actual
overlap composites inside the extensionality call.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
frontier.  The verified dependency path is now split as:
1. raw entry equality on reduced overlap composites;
2. abstract `GL` entrywise extensionality;
3. abstract pointwise-identified compatibility bridge.
The only remaining missing step is instantiating
`ambientChartCompatibility_of_entry_identified_maps` with the actual left and
right `AlgHom` composites.  The required hypotheses should be pointwise
identifications of those abstract maps with the raw left/right composites.

Failed approaches worth remembering: a theorem whose assumption was direct raw
equality of the two actual `AlgHom` composites still did not return after about
60 seconds and was removed.  The final theorem
`ambientChartCompatibility` as a direct application of
`ambientChartCompatibility_of_entry_identified_maps` to the actual composites,
with both pointwise-identification hypotheses proved by `rfl`, also did not
return after about 60 seconds and was removed.  The new bridge theorems check;
the remaining stall is specifically elaborating the actual composite maps at the
final instantiation boundary.

Exact next mathematical action: introduce the actual left and right composite
maps as small definitions whose types are fixed `R`-algebra maps, then prove
separate pointwise-identification lemmas for them against the raw left/right
composite expressions.  Do not combine these definitions, pointwise `rfl`
identifications, and the compatibility bridge in a single theorem; the final
application should refer only to named maps and named identification lemmas.
If defining the actual maps themselves stalls, use `AlgHom.copy` around an
already inferred composite with a simpler displayed `toFun`, but do not unfold
inside the extensionality proof.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`.
No `.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, named overlap AlgHom composites)

Mathematical progress made: added and checked the actual reduced overlap
`R`-algebra composite maps
`leftOverlapCompositeAlgHom` and `rightOverlapCompositeAlgHom` in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.  These
are named `AlgHom` versions of the already existing left/right ring-hom
composites and give the final compatibility frontier stable map names.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
frontier.  The checked ingredients now include named actual `AlgHom` composites,
the abstract pointwise-identified compatibility bridges, abstract entrywise
`GL` extensionality, and the raw reduced entry equality.  The remaining missing
step is still proving pointwise identifications between the named actual
`AlgHom` composites and the raw left/right expressions in a Lean-cheap form, or
otherwise applying the bridge without triggering composite-map reduction.

Failed approaches worth remembering: ordinary definitions
`leftOverlapCompositeAlgHom` and `rightOverlapCompositeAlgHom` check.  However,
separate pointwise `rfl` lemmas for arbitrary coordinates did not return after
about 60 seconds and were removed.  Entry-only `rfl` lemmas for the named maps
also did not return after about 60 seconds and were removed.  A fallback attempt
using `RingHom.copy` inside `AlgHom.mk` to display the pointwise function failed
with a deterministic timeout at `whnf` near the copied ring hom equality, and
was removed.  Therefore the viable retained progress is the named actual maps;
the blocker is theorem statements/proofs that force definitional reduction of
those composites against raw pointwise expressions.

Exact next mathematical action: avoid pointwise `rfl` lemmas for the named
composites.  Try proving `AmbientChartCompatibility` by changing the goal to
`leftOverlapCompositeAlgHom ... a = rightOverlapCompositeAlgHom ... a` and using
an equality of named maps, but prove the named-map equality from polynomial
compatibility via `GeneralLinearCoordinate.coordinate_algHom_ext_apply_of_eval_eq`
with named polynomial evals already in the file.  If this again stalls, the
closest prerequisite is an abstract theorem whose hypotheses are polynomial
values of two named `AlgHom`s, not pointwise definitional identifications with
raw composites.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`.
No `.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, equality-form coordinate extension and left polynomial bridge)

Mathematical progress made: added and checked
`GeneralLinearCoordinate.coordinate_algHom_ext_of_eval_eq` in
`RequestProject/Concrete/GeneralLinearCoordinate.lean`.  This is the equality
form of the determinant-localization extension theorem for two named polynomial
evaluations.  Also added and checked
`leftOverlapCompositeAlgHom_algebraMap_eq_leftOverlapPolynomialEval` in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`, showing
that the named left reduced overlap `AlgHom` composite agrees with the left
polynomial evaluation on polynomial-coordinate inputs.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
frontier.  The current shortest path is now: prove the corresponding right
named polynomial bridge, then use
`GeneralLinearCoordinate.coordinate_algHom_ext_of_eval_eq` with
`leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval` to get equality of
`leftOverlapCompositeAlgHom` and `rightOverlapCompositeAlgHom`; finally convert
that equality to `AmbientChartCompatibility` without unfolding the composites.
The right named polynomial bridge is the immediate missing theorem.

Failed approaches worth remembering: adding
`rightOverlapCompositeAlgHom_algebraMap_eq_rightOverlapPolynomialEval` with
proof `rfl` still did not return after about 60 seconds and was removed.  This
is narrower than earlier failures: the left named polynomial bridge checks, but
the right named polynomial bridge still triggers the expensive reduction.
Do not retry the same right `rfl` theorem unchanged.

Exact next mathematical action: prove the right named polynomial bridge without
asking Lean to reduce the right composite definition by `rfl`.  Try a theorem
whose right-hand evaluation is defined from the named `rightOverlapCompositeAlgHom`
itself, or prove an abstract coordinate-extension theorem where the right
polynomial evaluation is simply `fun p => rightOverlapCompositeAlgHom ...
(algebraMap _ _ p)`, so the right hypothesis is definitional inside the
abstract theorem and only the left-to-right polynomial equality must be proved.
Avoid theorem statements that equate `rightOverlapCompositeAlgHom ... (algebraMap
_ _ p)` directly to the raw `rightOverlapPolynomialEval` expression.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`;
`lake build RequestProject.Concrete.GeneralLinearCoordinate`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.
No `.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, named right polynomial evaluation)

Mathematical progress made: added and checked
`rightOverlapNamedPolynomialEval` in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`.  This is
the polynomial-coordinate evaluation induced directly by the named right
reduced overlap `AlgHom` composite, so future coordinate-extension attempts can
use a right evaluation whose compatibility with the named right map is
built into the definition rather than stated as the problematic raw right
`rfl` theorem.

Exact current theorem/frontier:
`QuotientIndexedTwoChartReducedDiagram.AmbientChartCompatibility` remains the
frontier.  The immediate missing theorem is now compatibility of the checked
left polynomial evaluation with `rightOverlapNamedPolynomialEval`, or an
abstract coordinate-extension application that only needs this named right
evaluation and avoids equating it directly with raw `rightOverlapPolynomialEval`.
The checked left polynomial bridge and equality-form coordinate extension theorem
remain available.

Failed approaches worth remembering: tried proving
`leftOverlapPolynomialEval_eq_rightOverlapNamedPolynomialEval` by induction on
`MvPolynomial`, using the named right evaluation directly.  This still did not
return after about 60 seconds and was removed.  The apparent hard substep is the
`X` case, where reducing `rightOverlapCompositeAlgHom` on a coordinate entry to
the raw right overlap expression triggers the same expensive reduction as the
right `rfl` bridge.  Do not retry the same induction proof unchanged.

Exact next mathematical action: avoid reducing `rightOverlapCompositeAlgHom` on
entries.  Try defining the named right `AlgHom` by entry/universal property
rather than by `AlgHom.comp`, so its values on matrix entries are controlled by
construction.  A viable route may be to use `GeneralLinearCoordinate.pointOfMatrix`
(or the representing universal property) to build a right-overlap point whose
matrix entries are the raw right overlap entry values, then prove it equals the
existing right composite as needed only after extensionality.  The closest
missing prerequisite is a right named map with cheap entry behavior.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake env lean RequestProject/Concrete/GeneralLinearCoordinate.lean`.
No `.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, reduced global ambient effectivity closed)

Mathematical progress made: the reduced-route global ambient effectivity input
is now a theorem with no remaining hypotheses.  Three layers were added.

1. `RequestProject/Concrete/AffineGroupBaseChange.lean`
   * `ker_includeRight`: for a surjective base map `R → S` with kernel `K`, the
     canonical algebra map `A → S ⊗[R] A` has kernel exactly `K · A`.  Proved
     from `Algebra.TensorProduct.rTensor_ker` transported through
     `Algebra.TensorProduct.lid`.
   * `AffineGroupHopf.ClosedSubgroup.ker_quotToBaseChangeQuot_le` and
     `ker_quotientScalarExtensionHom_le`: a coordinate of `O(G)/I` that dies in
     the base-changed quotient lies in the ideal generated by the image of
     `ker (R → S)`.
2. `RequestProject/Conditional/QuotientBaseGeometry.lean`
   * `ker_componentToOverlapLeft` and `ker_componentToOverlapRight`: the kernel
     of `R/I_i → R/(I_i+I_j)` is the image of `I_j` (resp. `I_i`).
3. `RequestProject/Conditional/AE3RepresentedQuotientAmalgam.lean`
   * `ker_quotientRestrictLeft_le`: the constructed left restriction to the
     overlap kills exactly the ideal generated by the other chart's ideal.

Using these, in
`RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`:
   * `ambientChartCompatibility` (reduced namespace) is proved.  The Lean
     obstacle recorded in the previous checkpoints was a *kernel* deterministic
     timeout, not an elaboration failure: the kernel cannot unfold
     `restrictRightAlgHom` through `AlgHom.comp`.  The fix is
     `leftOverlapComposite` / `rightOverlapComposite`, `RingHom` structures
     whose `toFun` is literally the raw composite, so `_apply` holds by a
     projection `rfl` that the kernel accepts.  Compatibility then follows from
     `GeneralLinearCoordinate.coordinate_ext_apply` applied to those two ring
     homs together with the already checked polynomial-level agreement.
   * `rightIdeal_le_ker_ambientToRight`: `I_right` dies on the right chart.
   * `ambientKernelMapCondition` is proved: `≤` from chart compatibility, and
     `≥` by lifting a right coordinate to the represented `GL` ambient,
     correcting it by an element of `I_right · O(GL)` supplied by
     `ker_quotientRestrictLeft_le`, and observing that this correction is
     invisible on the right chart.
   * `AmbientGlobalEffectivity.ofKernelMapCondition` and
     `ambientGlobalEffectivity` package the result; the latter takes no input.
4. `RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`
   * `ComponentwiseClosedEmbeddingIdentificationData.ofReducedAmbient`
     constructs the identification data with no ambient effectivity argument.

Axiom check: `ambientChartCompatibility`, `ambientKernelMapCondition`,
`ambientGlobalEffectivity` and `ofReducedAmbient` depend only on `propext`,
`Classical.choice`, `Quot.sound`.

Failed approaches worth remembering: do not state pointwise identifications
between a named `AlgHom.comp` composite and the raw right chart composite, in
any form (`rfl`, `simp only [defn, AlgHom.comp_apply]`, induction on
`MvPolynomial`).  Elaboration succeeds and the *kernel* then times out.  Use a
`RingHom`/`AlgHom` built with an explicit `toFun` lambda instead.

Exact current theorem/frontier: the two-chart reduced represented global closed
embedding no longer has an effectivity input.  The next frontier is upstream of
this file: the inputs of `QuotientIndexedTwoChartReducedDiagram` itself
(`ReducedBigCellEvidence` and `NilpotentThickeningRecoveryTheorem`), and the
equalizer flatness/smoothness packages consumed by the global amalgamation.

Targeted Lean verification completed this invocation:
`lake env lean RequestProject/Concrete/AffineGroupBaseChange.lean`;
`lake env lean RequestProject/Conditional/QuotientBaseGeometry.lean`;
`lake build RequestProject.Conditional.AE3RepresentedQuotientAmalgam`;
`lake env lean RequestProject/Conditional/AE3RepresentedGlobalClosedEmbedding.lean`;
`lake build RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation`.

---
Invocation checkpoint - Target M continuation (2026-08-23, IND input narrowing and gate repair)

Mathematical progress made: the proved global ambient effectivity was threaded
into the Va3 4.3.6 final-step interface in
`RequestProject/Conditional/AE3QuotientIndexedGlobalAmalgamation.lean`.

* `INDAmalgamatedReductivityData.ofSga3Identification` drops
  `componentwiseClosedEmbeddingIdentifiesClosure` as an input; it is now
  `ComponentwiseClosedEmbeddingIdentificationData.ofReducedAmbient`.
* `INDAmalgamatedReductivityData.ofActualLocalReductive` additionally drops
  `componentGroupsSplit` (it is the actual local reductivity, since
  `IsReductive` is `IsSplitReductive` in this formalization) and the endpoint
  adapter `globalReductive_of_actualReductive` (identity).
* `QuotientIndexedCoverDescentTheorems.ofActualLocalReductive` therefore builds
  the whole global theorem package from: a concrete localized smooth cover,
  actual local reductivity of the two component charts, connected component
  fibres, and the SGA3 amalgam identification.  The conclusion-shaped field
  `reductive_of_effective_quotient_descent` is no longer supplied by callers on
  this path.

Gate repair: `RequestProject/Audit/AE3P2QuotientTensorIntegralGate.lean`
required `quotientRestrictRightData` to mention
`AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom` directly.  The
source-ordered reduced-overlap refactor routes it through
`quotientRestrictRightDataOfEquality`, so the check now allows one indirection
step.  This was the only failing target in the full build.

Verification: `lake build` completes successfully (8647 jobs); semantic gates
report 0 violations and 120 findings; the assembled endpoint
`vasiu_corrected_AE3_reductive_closure_of_reducedRootCover` depends only on
`propext`, `Classical.choice`, `Quot.sound`.

Checked-and-already-present, do not redo: the "opposite coordinate ideal
membership" hypotheses of the smooth-cover route are literally vanishing
conditions, because the component ideal acts as zero on its own chart
coordinate algebra.  This is already formalized as
`leftComponentIdeal_smul_top_leftCoord_eq_bot`,
`rightComponentIdeal_smul_top_rightCoord_eq_bot`,
`leftOppositeCoordinateIdealMem_lift_iff_zero` and
`rightOppositeCoordinateIdealMem_lift_iff_zero` in
`RequestProject/Conditional/AE3RepresentedQuotientPatching.lean`.

Exact current theorem/frontier: on the reduced quotient-indexed path the
remaining inputs are exactly the named source/SGA3 boundaries: the reduced
big-cell evidence and nilpotent-thickening recovery theorem feeding the
diagram, actual local reductivity and connected fibres of the two component
charts, the SGA3 amalgam identification, the localized smooth cover, and the
strict-henselian descent boundary.  No conclusion-shaped input remains between
the represented `GL` ambient and the descended affine group.

---
Invocation checkpoint - Target M continuation (2026-08-23, roadmap correction: the AE.3 chain had no edge into TargetMSpine)

Direction change: the previous checkpoints optimized the highest-leverage edge
*inside the AE.3 subgraph*.  An import audit shows that was the wrong objective
function.

Finding: the source-correct quotient-indexed reduced AE.3 chain
(`AE3RepresentedGlobalClosedEmbedding`,
`AE3QuotientIndexedGlobalAmalgamation`, `AE3RootCoverQuotientIndexedGlobal`)
was imported by nothing outside itself.  Verified with

  grep -rln "AE3QuotientIndexedGlobalAmalgamation\|AE3RootCoverQuotientIndexedGlobal\
\|AE3RepresentedGlobalClosedEmbedding" --include="*.lean" RequestProject/

which returns only those modules themselves.  The Target-M spine reached AE.3
only through `TargetMAE3RepresentedBridge`, which attaches the *legacy* one-base
`AE3RepresentedAmalgamPilot` with its caller-supplied `EqualizerHopfDescent`.
So none of the recent AE.3 mathematics — including this session's unconditional
`ambientChartCompatibility` and `ambientKernelMapCondition` — counted toward
Target M, and the roadmap's own R0 rule ("every future work item must have a
visible edge into `TargetMSpine`") was being violated by the largest active
workstream.

Mathematical/structural progress made: new module
`RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean`.

* `IntegralQuotientIndexedAE3Data p hp` bundles the actual quotient-indexed
  reduced situation at universe 0 — DVR `O` with uniformizer `π`, `R₀`, the
  global base `R` with its reduced/noetherian/faithfully-flat structure, `M₀`,
  the free source data `G`, the chart type, the component ideal family, the
  per-chart Hopf closures, the reduced two-chart diagram `D` (which carries the
  reduced big-cell evidence and the nilpotent-thickening theorem) and the
  descent effectivity `E` — together with a genuine ring equivalence
  `R ≃+* IntLocalizedAt p hp`.
* `descendedAffineGroupOverBase` is `E.DescendedAffineGroup`;
  `descendedGroup` is its base change to `ℤ_(p)` along that equivalence.
* `descendedAffineGroupOverBase_coord` records that its coordinate algebra is
  the actual reduced coordinate equalizer.
* `TargetMAE3Attachment.ofQuotientIndexedReduced` attaches it to
  `ActualTargetMSpineInput`.
* `quotientIndexed_handoff_keeps_target_endpoint` exposes the Target-M
  conclusion together with reductivity of the constructed group.
* `descendedAffineGroupOverBase_smooth_reductive` restates
  `CorrectedAE3Global.QuotientIndexedReduced.H_RPrime_smooth_reductive` on the
  bridge carrier, so the AE.3 endpoint and the Target-M attachment provably
  speak about the same affine group rather than two unrelated ones.

Axiom check: `ofQuotientIndexedReduced`,
`quotientIndexed_handoff_keeps_target_endpoint`, `descendedGroup` and
`descendedAffineGroupOverBase_smooth_reductive` depend only on `propext`,
`Classical.choice`, `Quot.sound`.

Documents updated to match:
* `docs/reports/TARGET_M_RESIDUAL_BOUNDARY_CENSUS.md` — R2A row rewritten plus
  an "R2A correction" section recording the missing-edge finding.
* `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md` — R2A section, immediate execution
  order item 2, and the R0 no-major-round rule, which now names the concrete
  import-audit command instead of relying on intention.
* `docs/reports/WEIGHTED_ROADMAP_TRAVERSAL.md` — two new frontier rows and a
  scoring correction: `downstream-unlocks` is counted only along import paths
  that actually reach `RequestProject/Vasiu/`.
* `VASIU_FULL_FORMALIZATION_ROADMAP.md` (root) — marked superseded; it is the
  2026-08-14 planning baseline, while `docs/` holds the authoritative copy
  referenced by `docs/PROJECT_LAYOUT.md` and the Lean sources.

Exact current theorem/frontier: R2A is now exactly one object — the
source-specific comparison isomorphism between
`IntegralQuotientIndexedAE3Data.descendedGroup` (the AE.3 descended group over
`ℤ_(p)`) and `I.data.hodgeCover.coverIntegralModel.model`.  Everything on the
AE.3 side of that comparison is constructed rather than assumed.

Exact next mathematical action: construct that comparison, or reduce it to a
named source statement from Vasiu/Moonen about the integral model of the Hodge
cover.  Do not add further edges inside the AE.3 subgraph before this: by the
corrected scoring they unlock nothing at Target M until the comparison exists.

Targeted Lean verification completed this invocation:
`lake build RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge`;
`lake env lean RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean`.

---
Invocation checkpoint - Target M continuation (2026-08-23, R1--R7 rescan and same-closure R2A reduction)

Global Target-M frontier rescan: R2A remains globally highest leverage, but
for a sharper reason than the previous checkpoint.  It has a direct endpoint
edge through `TargetMAE3QuotientIndexedBridge`, removes the last arbitrary
comparison on the represented AE.3 attachment, and its elementary algebraic
part was ready.  R1A/R1B still require the intended nontrivial Shimura datum
and the source-specific good integral embedding; R1C requires a nontrivial Weil
restriction; R3's Messing/crystalline comparisons currently import the spine
rather than supply a premise used by it; R4 and R5 remain source-construction
programs without a shorter production edge; R6 is concentrated in the genuine
Va3 6.2.3/Va6 2.4.3 transfer theorem and external normalization/ICM semantics;
R7 is only the consumer of those upstream inputs.  Thus no other frontier had
the combination of a shorter visible path, fewer genuine assumptions, and
lower expected proof effort.

Mathematical progress made:

* `RequestProject/Concrete/AffineGroupMorphismProperties.lean` now proves the
  first-isomorphism/uniqueness lemma
  `comparisonOfClosedImmersionsWithSameKernel` and its
  `_isIsomorphism` theorem.  Two represented affine groups embedded as closed
  subgroups of the same ambient group with equal Hopf kernels are canonically
  isomorphic.  The proof passes through the actual quotient Hopf algebras and
  `HopfIdeal.quotientKerOfSurjectiveBialgEquiv`; it does not assume a
  comparison map or its bijectivity.
* `RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean` now constructs
  `IntegralQuotientIndexedAE3Data.integralAmbientGroup`, the base-changed
  integral `GL` ambient, and the actual morphism
  `descendedToIntegralAmbient` from the quotient-indexed descended group.
  `descendedToIntegralAmbient_isClosedImmersion` proves its coordinate map is
  surjective by base-changing the already proved reduced ambient effectivity.
* `TargetMAE3Attachment.ofQuotientIndexedSameIntegralClosure` removes the
  arbitrary `comparison` and `comparison_isIso` inputs from the source-shaped
  route.  Given the Hodge model's actual closed immersion into this same
  ambient and equality of the two schematic-closure Hopf kernels, it constructs
  the comparison and proves it is an isomorphism by the new uniqueness lemma.
  Its axiom set is only `propext`, `Classical.choice`, and `Quot.sound`.

Exact current production frontier: the R2A boundary is no longer an arbitrary
isomorphism between two unrelated affine groups.  It is the source theorem
that the Hodge integral model and the quotient-indexed AE.3 group are the same
schematic closure in the common integral `GL`.  In current Lean types this has
two Hodge-side pieces: (1) a represented closed immersion
`I.data.hodgeCover.coverIntegralModel.model -> X.integralAmbientGroup`; and
(2) equality of its coordinate kernel with the kernel of
`X.descendedToIntegralAmbient`.  The AE.3 ambient, its immersion, closedness,
and the comparison isomorphism following from kernel equality are all proved.

Failed approaches / constraints worth remembering: a comparison cannot be
proved from `IntegralQuotientIndexedAE3Data X` and `ActualTargetMSpineInput I`
alone, because the two records contain mathematically independent integral
groups.  Also, the present Hodge/Siegel carrier's
`SymplecticEmbeddingContext.f` is only a homomorphism on rational point groups;
it cannot supply the required represented integral closed immersion or an
equality of Hopf ideals.  Do not reintroduce a caller-supplied comparison map,
coordinate equivalence, or conclusion-shaped isomorphism under a new name.

Exact next mathematical action: extend the actual Hodge/Siegel production
carrier with the source's represented integral symplectic embedding (or derive
it from a more concrete integral-model-as-Zariski-closure construction), map
its ambient to `IntegralQuotientIndexedAE3Data.integralAmbientGroup`, and prove
that its Hopf kernel is the contraction of the same generic-fibre ideal used by
AE.3.  Then apply `ofQuotientIndexedSameIntegralClosure`.  The essential source
claim is Vasiu's identification of the reductive integral Hodge model with the
Zariski/schematic closure in `GL(L)`; equality follows from uniqueness of ideal
contraction once both presentations use the same generic ideal.

This branch remains globally highest leverage after the rescan.  Its remaining
obstruction is genuine source mathematics plus a missing represented Hodge
embedding carrier, not Lean engineering.  If that carrier expansion proves too
large for a bounded next invocation, the next independent frontier to compare
is R6's actual finite-level/normalization supplier, not further internal AE.3
engineering.

Verification completed:
`lake env lean RequestProject/Concrete/AffineGroupMorphismProperties.lean`;
`lake build RequestProject.Concrete.AffineGroupMorphismProperties RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge`;
`lake env lean RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean`.
No `.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: reductivity supplies Hodge flatness)

Fresh global R1--R7 rescan was required after the preceding same-closure edge.
R6 remains the genuine Va3 Lemma 6.2.3 / Va6 Proposition 2.4.3 source boundary:
the normalization, pro-etale, and ICM conclusions cannot be constructed from
the present carrier. R3 is not a supplier into `TargetMSpine`; R1, R4, and R5
have larger source-construction cones. R2A remained highest leverage because a
standard mathematical property missing from the local definition of
reductivity could be restored and immediately consumed by its production edge.

Mathematical progress: `SplitReductiveDatum` now includes
`Module.Flat k G.Coord`, restoring the flatness part of the standard SGA 3
notion, and `AffineGroupHopf.IsReductive.isFlat` exposes it. Every concrete
constructor proves this property: split tori by induction from Laurent-ring and
tensor-product flatness; `G_m` directly; trivial forms via the algebra
isomorphism obtained from the surjective structure map and Hopf counit;
transport via linear equivalence; and scalar extension via flat base change.

Production consequence: `ofQuotientIndexedSameGenericFibre`,
`ofQuotientIndexedCompatibleGenericFibre`, and
`ofQuotientIndexedGenericFibreToHodgeGroup` derive Hodge flatness from
`coverIntegralModel.modelReductive.isFlat`. They no longer accept flatness as
input. The temporary injectivity-based attachment was removed, so generic-fibre
coordinate injectivity is no longer a Target-M assumption.

Exact current production frontier: R2A requires precisely (1) a represented
closed immersion from the Hodge integral model into `X.integralAmbientGroup`,
(2) an isomorphism from `X.descendedGroup.baseChange Q` to rational
`coverGroup`, and (3) commutativity in the rational ambient. Flatness of both
models, generic Hopf-ideal equality, integral closure-kernel equality, and the
integral comparison isomorphism are derived.

Failed approaches worth remembering: root generation without flatness does not
prove coordinate flatness; intersecting Hopf kernels is circular because the
needed coideal exactness uses flatness. `SymplecticEmbeddingContext.f` is only a
rational point-group map, not a represented morphism. R6's normalization
library cannot instantiate the transfer because the carrier lacks the generic
scheme morphism needed to construct the normalization.

Exact next mathematical action: formalize the represented Hodge embedding into
integral `GL(L)` (or define the model as that schematic closure), identify the
AE.3 rational generic fibre with `coverGroup`, and prove the ambient triangle;
then apply `ofQuotientIndexedGenericFibreToHodgeGroup`. This branch remains
globally highest leverage for the completed subedge, but rescan next invocation
because the remaining comparison is source-specific.

Verification passed for `ReductiveGroupScheme.lean`,
`SplitReductiveBaseChange.lean`, and `TargetMAE3QuotientIndexedBridge.lean`.
The targeted build of `TargetMAE3QuotientIndexedBridge`, `TargetMSpine`, and
`R2ARegression` completed successfully; production constructors retain only
`propext`, `Classical.choice`, and `Quot.sound`. No marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, global frontier corrected to R6; Hodge generic density proved)

Fresh global R1--R7 rescan: the import and premise audit changes the global
ranking. `TargetMAE3Attachment` preserves and augments the conclusion of
`TargetMSpine`, but it is not a premise of `targetMSpine`; therefore the
remaining R2A represented comparison is important auxiliary source
formalization, not the highest-leverage premise of Target M itself. The exact
production premise at the endpoint is R6's `Va3Lemma623TransferTheorem`.
R1's Shimura/good-embedding/Weil-restriction data are upstream fields of its
carrier, while R3, R4, and R5 currently have no shorter import path that
discharges this endpoint premise.

R6 source-boundary audit: the repository already proves genuine normalization
base change, fpqc descent of morphisms, ascent/descent of the extension
property, and `ICMBaseChange.baseChange_isICM` / `descent_isICM`. These cannot
yet instantiate the production `ModelGeometryBoundary.IsIntegralCanonicalModel`
or `Va3Lemma623TransferTheorem`, because `CorrectedPreabelianTransferData`
carries only an abstract ICM predicate and an `IntegralModelScheme`; it omits
the actual generic Shimura variety, its structure morphism, and the generic
fibre isomorphism required by `ICMGeometry.IsIntegralCanonicalModel`. Thus R6
is globally highest leverage but is presently a genuine source-carrier
boundary, not a bounded Lean obstruction. Do not add another theorem-shaped
transfer interface around it.

Mathematical progress completed on the nearest ready production prerequisite:

* `GenericFibreLocalization.incl_injective_of_flat` proves that for a domain
  and its fraction field, a flat algebra embeds in its scalar extension. This
  is the affine statement that a flat model is schematically dense in its
  generic fibre.
* `IntegralModelAtP.toGenericFibre_injective` applies the theorem to every
  Hodge integral model, deriving density from
  `modelReductive.isFlat`. No injectivity field or caller hypothesis is added.
  This is the source fact required when the Hodge model is constructed as the
  schematic closure of its rational representation.

Exact current Target-M production frontier: construct
`Va3Lemma623TransferTheorem D` for the actual corrected preabelian datum. The
first formalization gap on that route is to enrich/replace the production ICM
carrier with the actual generic variety, generic structure map, and generic
fibre isomorphism, so that the already-proved ICM base-change and normalization
theorems can apply. After that, the remaining genuine Va3/Va6 step is the
derived-isogeny transfer producing the target normalization as a pro-etale
cover of an open-and-closed component and proving its extension property.

Exact R2A auxiliary frontier remains: represented Hodge closed immersion into
the common integral `GL`, AE.3 rational generic-fibre isomorphism to
`coverGroup`, and ambient commutativity. Hodge flatness and generic density are
now both derived.

Failed approaches worth remembering: the quotient-indexed datum contains no
hidden relation between its source generic group and the Hodge `coverGroup`;
the records are independent. The legacy factored preabelian passage is not in
the `TargetMSpine` production cone. Existing ICM base-change results cannot be
connected merely by adapting predicates: the missing generic scheme objects
must be supplied as actual mathematics.

Exact next mathematical action: work on R6, not AE.3. Introduce the actual
generic-variety/generic-fibre data into the corrected production model carrier
and replace the abstract ICM occurrence along that route by
`ICMGeometry.IsIntegralCanonicalModel`; then apply the existing base-change and
normalization theorems to remove the corresponding pieces of the Va3 transfer
boundary. This branch is now globally highest leverage.

Verification completed:
`lake env lean RequestProject/Concrete/GenericFibreLocalization.lean`;
`lake env lean RequestProject/Conditional/CorrectedHodgeCoverSourceData.lean`;
and targeted build of `CorrectedHodgeCoverSourceData`, `TargetMSpine`, and
`TargetMAE3QuotientIndexedBridge`. No completion or user-input marker was
created.

---
Invocation checkpoint - Target M continuation (2026-08-23, R6 concrete ICM integration)

A fresh global R1--R7 rescan was performed because the preceding checkpoint
had corrected the production ranking and reached a source-carrier boundary.
R6 remains globally highest leverage: `Va3Lemma623TransferTheorem` is an
explicit premise of `TargetMSpine`, whereas R2A still augments the endpoint but
does not discharge a premise. R1 has a much larger construction cone; R3--R5
have no shorter supplier edge into the spine; R7 is the endpoint itself.

Mathematical progress: the arbitrary
`ModelGeometryBoundary.IsIntegralCanonicalModel` predicate and its independent
`icm_smooth` implication have been removed. `ModelGeometryBoundary` now chooses
an actual generic Shimura scheme over `Frac(O_(v))`, its actual structure map,
and Vasiu's healthy-regular test class. Being an integral canonical model is
definitionally the existence of an actual generic-fibre isomorphism satisfying
`ICMGeometry.IsIntegralCanonicalModel`: actual smoothness, surjectivity,
compatibility over the fraction field, and the actual extension property.

The corrected production datum now derives, rather than postulates,
`baseModel_smooth`, `coverModel_smooth`, `baseModel_surjective`, and the actual
extension properties of both base and cover models. The concrete nonvacuity
model was rebuilt using `ICMGeometry.idGenericIso` and the proved theorem
`isIntegralCanonicalModel_id`. The empty-model restrictiveness theorem now
fails by actual nonsurjectivity, not by an ad hoc equality predicate. This
change propagates definitionally through `Va3Lemma623TransferTheorem`,
`gst_8_2_4_preabelian_transfer`, and `TargetMSpine`: their target ICM conclusion
now contains the full generic-fibre and EP mathematics.

Exact current production frontier: construct `Va3Lemma623TransferTheorem D`.
Its ICM conclusion is no longer an abstract boundary proposition. The first
remaining removable R6 abstraction is
`ModelGeometryBoundary.IsNormalizationOfIn`. The existing
`SchemeNormalization.IsNormalizationOfIn` cannot yet replace it because the
production carrier does not supply the actual morphism from the selected
generic Shimura variety to `baseModel` (and, after localization, to
`baseModelOverTargetPrime`) together with its quasi-compact and
quasi-separated instances. Once that morphism is present, the normalization
scheme, normalization morphism, integrality, and universal property are already
constructed in `SchemeNormalization.lean`.

Failed approaches / constraints worth remembering: merely identifying the
boundary's generic scheme is insufficient to define normalization "in" it;
normalization is indexed by an actual morphism from that generic scheme to the
model. Do not reintroduce an arbitrary ICM predicate, a conclusion-shaped ICM
witness field, or another transfer wrapper. The existing
`isIntegralCanonicalModel_of_isNormalizationOfIn` theorem also still requires
smoothness, surjectivity, a generic-fibre isomorphism over the fraction field,
and EP for the constructed normalization; normalization alone does not prove
the Va3/Va6 transfer.

Exact next mathematical action: enrich the corrected R6 source data with the
actual cover and target generic-to-model morphisms required by
`SchemeNormalizationData`, replace the boundary normalization occurrences by
`SchemeNormalization.IsNormalizationOfIn`, and construct the normalization
objects rather than existentially postulating them in the transfer theorem.
Then use the already exposed base/cover extension properties plus the existing
normalization/base-change theorems to narrow `Va3Lemma623TransferTheorem` to the
genuine derived-isogeny facts: the open-and-closed component, pro-etale cover,
and transfer of EP/generic-fibre compatibility. This R6 branch remains globally
highest leverage.

Verification passed:
`lake env lean RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`;
`lake env lean RequestProject/Vasiu/TargetMSpine.lean`; and a targeted build of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge` (8142 jobs). No
`.codex-runs/TARGET_M_COMPLETE` or `.codex-runs/NEEDS_USER` marker was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: target normalization made scheme-theoretic)

A fresh global R1--R7 rescan was required because the preceding cycle removed
the abstract ICM predicate and reached the next genuine R6 source boundary.
R6 remains globally highest leverage: `Va3Lemma623TransferTheorem` is still a
literal input to `TargetMSpine`; R2A is connected but augments rather than
supplies that input; R1 has a substantially larger construction cone; and
R3--R5 do not presently offer a shorter production edge into the endpoint.

Mathematical progress: the target normalization conclusion of
`Va3Lemma623TransferTheorem`, `gst_8_2_4_preabelian_transfer`, and
`TargetMConclusion` no longer uses the caller-chosen
`ModelGeometryBoundary.IsNormalizationOfIn` predicate. `GenericToModelMap`
carries the actual morphism from the selected target generic Shimura variety
to `baseModelOverTargetPrime`, together with the quasi-compact and
quasi-separated hypotheses required by relative normalization. The target
claim is now exactly
`SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i)`: the produced model
is isomorphic over the base to Mathlib's constructed relative normalization.

This concrete normalization statement reaches `TargetMSpine` and the
Vasiu-pro-etale endpoint. `R6Regression` consumes it to derive the actual
`AlgebraicGeometry.IsIntegralHom (n ≫ i)` property of the target
normalization morphism, a genuine geometric consequence unavailable from the
former arbitrary predicate.

Exact current production frontier: construct `Va3Lemma623TransferTheorem D`.
Its target output now contains an actual generic-to-model map, actual relative
normalization, and the concrete generic-fibre/extension-property ICM notion.
The remaining normalization abstraction is source-side only:
`CorrectedPreabelianTransferData.coverNormalization_isNormalization` still
uses `B.IsNormalizationOfIn`, because the carrier lacks the actual map from
the cover generic Shimura variety to `baseModel`. The genuinely external
target facts remaining in Va3/Va6 are production of the open-and-closed
component, the pro-etale cover, and transfer of the actual ICM clauses along
the derived isogeny.

Failed approaches / constraints worth remembering: an actual normalization
cannot be indexed only by a generic scheme; it requires a specified
generic-to-model morphism and QC/QS hypotheses. These are now mathematical
data, not a replacement proposition. Removing the source-side boundary also
requires rebuilding the concrete DVR model as the normalization of
`Spec O_(v)` in `Spec Frac(O_(v))`; do not replace that obligation by a fresh
arbitrary witness. A direct Lean check of `TargetMSpine.lean` initially read a
stale imported `.olean`; rebuilding the changed source module resolved it, so
this was build ordering rather than a theorem-representation failure.

Exact next mathematical action: add the cover generic-to-base-model morphism
to `CorrectedPreabelianTransferData`, replace
`coverNormalization_isNormalization` by
`SchemeNormalization.IsNormalizationOfIn`, and prove the concrete DVR model
using integrally closedness of `O_(v)` and the affine normalization comparison
in `SchemeNormalization.lean`. Then use the actual source normalization and
the already-derived cover extension property to narrow Va3/Va6 further. R6
remains globally highest leverage.

Verification passed: targeted build of
`CorrectedPreabelianTransferSourceData`, `TargetMSpine`, and `R6Regression`
(8059 jobs); direct Lean checks of `TargetMSpine.lean` and `R6Regression.lean`;
and downstream build of `TargetMAE3QuotientIndexedBridge` and `R7Regression`
(8142 jobs). `git diff --check` is clean. No completion or user-input marker
was created.

---
Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: source normalization boundary eliminated)

A fresh global R1--R7 rescan was performed before selecting work. R6 remained
globally highest leverage: `Va3Lemma623TransferTheorem` is a literal premise
of `TargetMSpine`; R2A is connected to production but augments rather than
constructs that premise; R1 has a much larger construction cone; and R3--R5
offer no shorter visible route to the endpoint.

Mathematical progress: the last arbitrary normalization predicate was removed
from `ModelGeometryBoundary`. `CorrectedPreabelianTransferData` now carries
the actual cover-generic-to-base-model morphism, with the QC/QS hypotheses
needed for relative normalization, and requires the concrete statement
`SchemeNormalization.IsNormalizationOfIn coverGenericToBaseModel.hom
coverNormalization`. Thus both the source and target normalization assertions
in the Va3/R6 production path are now scheme-theoretic rather than
caller-chosen propositions.

The concrete DVR source model is proved to satisfy this condition. For an
integrally closed domain `A` with fraction ring `K`, the normalization
morphism `Spec (Normalization A K) ⟶ Spec A` is proved to be an
isomorphism, using the equality of the integral closure with `A` and the
injectivity of the fraction-ring map. Transporting the canonical affine
normalization witness along this isomorphism proves that the identity of
`Spec A` is the normalization in `Spec K`. Specialization to `O_(v)` supplies
the source datum. The source normalization now also yields the actual
`AlgebraicGeometry.IsIntegralHom coverNormalization` fact in `R6Regression`.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`. No abstract normalization predicate remains.
The only caller-selected predicate remaining in `ModelGeometryBoundary` is
`IsProEtaleCover`; the source data already has the actual
`ProEtale.IsVasiuProEtaleCover` structure, currently connected through a
separate retyping endpoint. Beyond that cleanup, the genuine Va3 source
content is production of the open-and-closed component and transfer of the
actual extension-property clauses along the derived isogeny.

Failed approach worth remembering: directly specializing the generic-fibre
normalization lemma at `O_(v)` selected Mathlib's special `AtPrime`
fraction-field algebra instance, while `ICMGeometry.genericInclusion` had
been defined through the generic Ore-localization instance. The proposition
types were not definitionally equal. The successful representation proves
and bundles the generic `O` lemmas before specializing; do not try to solve
this collision with ad hoc casts at the concrete prime.

Exact next mathematical action: because this cycle closed a major production
edge, perform another global R1--R7 rescan. If R6 remains highest leverage,
replace the arbitrary `IsProEtaleCover` field by the actual
`ProEtale.IsVasiuProEtaleCover` carrier and remove the redundant retyping
step, then attack the first genuine Va3 transfer obligation (open-and-closed
component or extension-property transport), not another wrapper layer.

Verification passed: direct Lean checks of `SchemeNormalization.lean` and
`CorrectedPreabelianTransferSourceData.lean`, plus a targeted downstream build
of `SchemeNormalization`, `CorrectedPreabelianTransferSourceData`,
`TargetMSpine`, `R6Regression`, `R7Regression`, and
`TargetMAE3QuotientIndexedBridge` (8143 jobs). `git diff --check` is clean.
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: R3 `D_Messing` finite freeness proved)

This checkpoint supersedes all older active-objective text. A fresh global
R1--R7 rescan was performed because the preceding R6 cycle reached genuine
source boundaries. R6 remains the sole literal supplier of the
`Va3Lemma623TransferTheorem` premise of `TargetMSpine`, but its next steps
require source-specific healthy-regular and finite-etale Shimura theorems that
are not encoded by the present arbitrary test predicate and QC/QS generic-map
carrier. R2A is likewise blocked by the absent comparison between independent
AE.3 descended-group and Hodge-model carriers. R1 has a substantially larger
missing Shimura construction cone; R4--R5 are later crystalline structure;
R7 is downstream. R3 therefore offered the highest-leverage internal
mathematical theorem available from hypotheses already on its production
object, and was selected rather than extending infrastructure at either
source boundary.

Mathematical progress: finite freeness of the actual Messing Dieudonne carrier
is now unconditional on every `ActualHodgeMethodICarrier`.

* `AugmentedAlgebra.omega_finite_of_noetherian_carrier` proves that `I/I^2`
  is finite over the base when the augmented coordinate ring is noetherian.
  Finite coordinate-ring generators of the augmentation ideal generate the
  cotangent quotient over the base because the coordinate action factors
  through the augmentation.
* `AugmentedAlgebra.lieAlg_finite_of_omega_finite` proves that the dual of a
  finite module over a noetherian ring is finite, by embedding it into the
  dual of a finite free presentation. Together these give
  `lieAlg_finite_of_noetherian` without smoothness.
* `AffineIdentityChart.coordAug_finitePresentation` transports local finite
  presentation of a group structure morphism to the coordinate algebra of an
  affine identity chart. The finite-type/noetherian consequence and the
  intrinsic/chart linear equivalence give
  `AffineIdentityChart.lieTangent_finite_of_lfp`.
* For a Messing extension, `proj : E -> A` is locally of finite presentation
  and the abelian-scheme structure map is smooth, hence locally of finite
  presentation. Their composite is the actual structure map `E -> S` by the
  over-category equation. `ActualHodgeMethodICarrier.dMessing_freeFinite`
  applies the chart theorem to obtain finite `Lie(E)`, then the existing dual
  and PID arguments prove the production statement
  `DMessingFreeFiniteStatement`.
* `actual_hodge_method_r3_dMessing_is_freeFinite` exposes the new theorem on
  the R3 regression surface. Tangent surjectivity is no longer needed for
  finite freeness of `D_Messing`; it remains relevant only to the stronger
  claim that `Lie(E)` itself is free/projective and to the current
  Lie-dual base-change comparison.

Failed approaches worth remembering: a shorter route would descend
smoothness of `E -> A` from its smooth self-pullback along the fppf projection.
The repository proves the self-pullback theorem, but the pinned Mathlib has no
direct smooth-morphism fpqc descent instance available here. No new descent
axiom was introduced. The successful proof only needs local finite
presentation and noetherian commutative algebra, and so is strictly weaker
and more direct. Also, the ring-hom finite-presentation composition order is
opposite the visual scheme-morphism order; the checked proof composes the
chart appTop theorem first with the `Gamma(Spec R) ~= R` isomorphism theorem.

Exact current production frontier: R3's finite-generation/freeness assertion
for the actual `D_Messing = Lie(E)^dual` carrier is closed and verified. The
remaining R3 base-change theorem still carries actual universal-extension
base change, intrinsic Lie base change, and finite-free `Lie(E)` inputs; this
cycle did not pretend that finite freeness of the dual alone proves those
comparison theorems. R6 remains the closest path into `TargetMSpine`, but is
still at the genuine source theorem boundary described in the preceding
checkpoint: healthy-regular restriction, finite-etale/component behavior of
the generic central-isogeny Shimura morphism, component selection and
pro-etale factorization, then EP/ICM transport. R2A remains independently at
the source-specific descended-group/Hodge-integral-model comparison.

Exact next mathematical action: because this cycle closed a major R3 theorem,
perform another global R1--R7 rescan before continuing. Compare (a) whether
the new finite `Lie(E)` theorem can remove a genuine hypothesis from the R3
Lie/base-change chain without assuming projectivity, against (b) the smallest
source-faithful formalization of the R6 finite-etale generic Shimura theorem,
and (c) the R2A quotient-indexed descended-group/Hodge-model comparison. Prefer
the branch with an encoded mathematical relationship and a visible production
consumer; do not add an assumption-shaped comparison or generic descent gate.
R6 remains globally highest leverage by direct dependency, but R3 was the
highest-leverage executable internal branch in this invocation.

Verification passed: targeted builds of
`RequestProject.Crystalline.LieAlgebraAffine`,
`RequestProject.Crystalline.LieTangentAffineComparison`,
`RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and
`RequestProject.Vasiu.TargetMSpine` (up to 8114 jobs), plus `git diff --check`.
Target M is not complete, no indispensable human input is required, and
neither completion nor user-input marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: reflex-prime arithmetic base map constructed)

A fresh global R1--R7 production rescan was performed because the preceding
cycle both sharpened the R6 target-normalization edge and spent substantial
effort at a Lean-only fraction-field instance collision. R6 remains globally
highest leverage: `Va3Lemma623TransferTheorem` is the sole literal
mathematical premise of `TargetMSpine`. R2A's modern quotient-indexed AE.3
chain is connected to production, but only augments a supplied Target-M input
and still lacks the source-specific comparison with the Hodge-cover integral
model. R1 still requires the larger Deligne/embedding/Weil-restriction cone;
R3--R5 expose no shorter supplier into the spine; R7 is downstream.

Mathematical progress: the actual inclusion of reflex number fields and the
actual lying-over relation now induce the complete arithmetic base-change
diagram used in GST §8.2.4.

* `ReflexPrimeDatum.localFractionEquiv` constructs the canonical equivalence
  between the fraction field of `O_(v)` and the fraction field of the original
  ring of integers, and proves compatibility with localized elements.
* `ReflexPrimeDatum.fractionRingHom` transports the reflex-field inclusion to
  an actual homomorphism
  `Frac(O_(v)) → Frac(O_(v₂))`; `fractionRingHom_algebraMap` proves that it
  restricts to the already constructed local-ring homomorphism.
* `CorrectedPreabelianTransferData.genericLocalizationHom` and
  `genericBaseMap` expose the resulting generic arithmetic morphism, while
  `genericBaseMap_compat` proves the actual commutative square with the two
  generic inclusions and `Spec(O_(v₂)) → Spec(O_(v))`.
* `arithmeticBaseMap` packages those constructed morphisms in the existing
  `ICMBaseChange.ArithmeticBaseMap` API, so its canonical generic-fibre
  base-change theorems are directly available to the R6 production branch.

No conclusion of Target M, no normalization witness, and no arbitrary
functoriality proposition was added. The previous Lean-engineering obstruction
is closed: the successful construction conjugates the fraction-field lift
through canonical local-fraction equivalences and unfolds the distinguished
`AtPrime` algebra map only at the compatibility proof boundary. It does not
replace global typeclass instances. Failed approaches worth remembering are
directly overriding the special `AtPrime` fraction algebra with the generic
Ore-localization algebra, and trying to identify the resulting maps by
definitional equality; both select incompatible instance paths.

Exact current production frontier: construct the actual generic Shimura
scheme morphism induced by `targetToBase` and level compatibility over
`D.arithmeticBaseMap`. The arithmetic integral map, generic map, and their
compatibility are now internal theorems, and the target relative normalization
is already constructed once this Shimura morphism is available. The current
`ModelGeometryBoundary` merely chooses generic Shimura varieties independently
and records no datum-level functoriality, so category theory cannot manufacture
this morphism from the group homomorphism alone. After constructing/translating
that genuine source functoriality, use the base model's actual generic-fibre
ICM isomorphism and the canonical generic-fibre base-change isomorphism to
build the target `GenericToModelMap`, removing `g` from the output of
`Va3Lemma623TransferTheorem`. The remaining Va3/Va6 mathematics is then the
open-and-closed component, pro-etale factorization, and extension-property/ICM
transfer along the central derived isogeny.

Exact next mathematical action: formalize the minimal source-level generic
Shimura functoriality datum for the already-carried Shimura-pair morphism and
compatible hyperspecial levels: an actual scheme morphism over
`D.genericBaseMap`, with only the quasi-compact/quasi-separated facts needed
for normalization. Compose it with the base model's proved generic-fibre
identification and `ICMBaseChange.baseChangeGenericIso` to construct the
target generic-to-model map. Do not put the open/clopen, pro-etale,
normalization, EP, or ICM conclusion into that datum. R6 remains globally
highest leverage; if this requires a major absent construction of Shimura
varieties rather than a faithful source translation, record that genuine
source boundary and rescan R2A/R1 instead of adding a theorem-shaped wrapper.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean` and targeted downstream build of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8064 jobs). Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: base-changed source normalization is integral and surjective)

A fresh global R1--R7 production rescan was performed. R6 remains globally
highest leverage because `Va3Lemma623TransferTheorem` is the sole literal
mathematical premise of `TargetMSpine`. R2A is now connected but only augments
the conclusion; its remaining Hodge/AE.3 comparison does not discharge the
spine premise. R1 still requires the nontrivial Shimura/embedding/Weil
restriction construction cone. R3--R5 have no shorter supplier edge into the
endpoint, and R7 is the downstream consumer. The checkpoint's suggested
pro-etale cleanup was rechecked against current code and is already complete:
both source and target use `ProEtale.IsVasiuProEtaleCover` directly.

Mathematical progress: the actual morphism
`coverNormalizationOverTargetPrime`, already proved to be the pullback of the
scheme-theoretic source normalization, is now proved integral by stability of
`AlgebraicGeometry.IsIntegralHom` under arbitrary base change. It is also
proved surjective from its concrete Vasiu pro-etale realization. Thus the
pre-derived-isogeny R6 geometry over `O_(v₂)` now contains an actual integral
surjective Hodge-cover normalization morphism; neither property remains for a
later transfer theorem to assume.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`. The remaining genuine source content is the
Shimura-variety morphism induced by `(G₂,X₂) → (G,X)`, selection of its
open-and-closed component under the finite central derived isogeny, and
transport of generic-fibre compatibility and the healthy-regular extension
property to the target normalization. Normalization, pro-etale base change,
source/ambient smoothness and surjectivity, and now integrality/surjectivity of
the base-changed source cover are internal theorems.

Failed approaches / constraints worth remembering: do not add back an
arbitrary `IsProEtaleCover`; the concrete carrier is already in production.
Pro-etaleness alone supplies surjectivity but not the lifting theorem needed
for EP. Relative normalization does not commute with an arbitrary base change
merely from its universal property; only its integrality and the concrete
pro-etale cover property have been transported here. The first attempted Lean
proof used the stale theorem name `coverNormalization_integral`; the existing
proved source theorem is `coverNormalization_isIntegralHom`, after which
`MorphismProperty.of_isPullback` closes the base-change argument.

Exact next mathematical action: add/construct the actual generic Shimura
scheme morphism induced by the already-carried map of Shimura pairs
`targetToBase`, and use it to build the target `GenericToModelMap` and its
relative normalization rather than returning those objects existentially from
`Va3Lemma623TransferTheorem`. Then isolate and prove/translate the genuine
derived-isogeny component and EP-transfer theorem on those constructed
objects. R6 remains globally highest leverage; if that generic Shimura
functoriality cannot be represented without a major new source theory, record
it as the precise source boundary and rescan independent frontiers rather than
adding another theorem-shaped wrapper.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean` and targeted build of
`RequestProject.Vasiu.TargetMSpine` and `RequestProject.Vasiu.R6Regression`
(8061 jobs). Target M is not complete, no indispensable human input is
required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: complete reflex-prime arithmetic base square)

This checkpoint supersedes all older active-objective text. A fresh global
R1--R7 rescan again selected R6: `Va3Lemma623TransferTheorem` remains the sole
literal missing premise of `TargetMSpine`; R2A is production-connected but
augmentative, R1 has a larger construction cone, R3--R5 have no shorter
supplier edge, and R7 is downstream.

Mathematical progress: the inclusion of reflex fields and prime lying-over
relation now construct not only the injective local map
`O_(v) → O_(v₂)`, but also the actual fraction-field map and the full
commutative arithmetic base square. The new canonical local-fraction
equivalences, `ReflexPrimeDatum.fractionRingHom`, and its algebra-map
compatibility prove the generic map from source mathematics. The definitions
`genericLocalizationHom`, `genericBaseMap`, and `arithmeticBaseMap` expose it
through the existing `ICMBaseChange.ArithmeticBaseMap` production API.

The earlier Lean-only obstruction is closed. Directly overriding Mathlib's
special `AtPrime` fraction algebra with the generic Ore algebra failed because
the two inferred maps were not definitionally equal. The successful proof
conjugates through canonical fraction-field equivalences and unfolds the
distinguished `AtPrime` algebra map only at the final compatibility boundary;
do not revive global instance overrides or ad hoc casts.

Exact production frontier: construct/translate the generic Shimura scheme
morphism induced by `targetToBase` and level compatibility over
`D.arithmeticBaseMap`. The current `ModelGeometryBoundary` selects the source
and target generic Shimura varieties independently and contains no
datum-level functoriality, so this morphism is genuine missing source
mathematics, not derivable category-theoretically from the group homomorphism.
Once supplied constructively, combine it with the base model's actual generic
fibre ICM isomorphism and `ICMBaseChange.baseChangeGenericIso` to build the
target `GenericToModelMap`, thereby removing `g` from the output of
`Va3Lemma623TransferTheorem`. Target relative normalization is already
internal. The residual Va3/Va6 theorem is then exactly the open-and-closed
component, pro-etale factorization, and EP/ICM transfer along the central
derived isogeny.

Exact next mathematical action: add the minimal generic-Shimura
functoriality carrier—an actual scheme morphism over `D.genericBaseMap` with
only the QC/QS facts used by normalization—and construct the generic-to-model
map through the canonical generic-fibre base change. Do not include any
open/clopen, pro-etale, normalization, extension-property, or ICM conclusion
in that carrier. R6 remains globally highest leverage at this checkpoint; if
this functoriality requires a major absent theory of Shimura varieties rather
than a faithful source translation, record that genuine source boundary and
rescan R2A/R1.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean` and targeted build of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8064 jobs). `git diff --check` is clean.
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: target normalization constructed internally)

A fresh global R1--R7 rescan was performed because the preceding invocation
reached the genuine R6 Shimura-functoriality boundary. R6 remains globally
highest leverage: `Va3Lemma623TransferTheorem` is still the literal premise of
`TargetMSpine`; R2A only augments an already supplied spine input; R1's
nontrivial Shimura/embedding/Weil-restriction cone is larger; R3--R5 have no
shorter production supplier; and R7 is downstream. Unlike the remaining
source theorem itself, construction of the target relative normalization was
ready from existing scheme mathematics and was selected.

Mathematical progress: for every actual target generic morphism `g`,
`CorrectedPreabelianTransferData.targetNormalizationData` now forms the
scheme-normalization datum over `Spec O_(v₂)`,
`targetNormalizationModel` constructs its relative normalization as the
actual target integral-model carrier, and `targetNormalizationMorphism`
exposes the constructed integral morphism to `M_{O_(v₂)}`. The theorem
`targetNormalization_isNormalization` proves definitionally that this is the
normalization in `g`.

Consequently `Va3Lemma623TransferTheorem` no longer existentially returns an
arbitrary `M₂` together with a normalization witness. Its output uses the
constructed `targetNormalizationModel g` and retains only the genuine source
claims: an open-and-closed component, a pro-etale map from the constructed
normalization to that component, equality of its composite with the canonical
normalization morphism, and the actual ICM property. The production theorem
`gst_8_2_4_preabelian_transfer` reconstructs the unchanged Target-M endpoint
from these sharper facts. The reflexive represented transfer was rebuilt by
the uniqueness isomorphism of relative normalization; pro-etaleness and the
ICM property transport across that actual isomorphism.

Exact current production frontier: construct the remaining content of
`Va3Lemma623TransferTheorem D`. The first missing object is now isolated
exactly: the actual morphism from the selected target generic Shimura variety
to `baseModelOverTargetPrime` induced by the already-carried map of Shimura
pairs `targetToBase` and level compatibility. Once that `g` is constructed,
the target normalization and its integrality exist internally. The remaining
genuine Va3/Va6 theorem is selection of the open-and-closed component under
the central derived isogeny, the pro-etale factorization of the constructed
normalization through it, and transfer of generic-fibre compatibility and EP
showing that constructed normalization is an ICM.

Failed approaches / constraints worth remembering: an arbitrary
`ModelGeometryBoundary` chooses generic Shimura varieties independently and
contains no functoriality map, so `g` cannot be derived from `targetToBase` by
Lean or category theory alone. Do not reintroduce an arbitrary target model or
normalization witness: those are now constructed. Transporting the reflexive
ICM required the normalization factorization equality with the correct
orientation; using the normalization isomorphism backwards gives the actual
map from the canonical normalization to the ambient model.

Exact next mathematical action: formalize source-level functoriality of
generic Shimura varieties for the actual Shimura-pair morphism and compatible
hyperspecial levels, and use it to construct the target `GenericToModelMap`
from `targetToBase` rather than returning `g` from the transfer theorem. Then
attack the derived-isogeny open-component/pro-etale/EP theorem on the already
constructed normalization. R6 remains globally highest leverage. If generic
Shimura functoriality requires a major absent Shimura-variety theory, record
that precise source boundary and rescan R1/R2A rather than replacing it with a
conclusion-shaped field.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean`; targeted build of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8063 jobs). Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: reflex-prime base extension proved injective)

A fresh global R1--R7 rescan was performed because the preceding cycle closed
the arbitrary target-normalization edge and exposed genuine Shimura-variety
functoriality. R6 remains the shortest production path: its transfer theorem
is a literal `TargetMSpine` premise. R2A is connected but only augments the
endpoint and still lacks the represented Hodge immersion/rational comparison;
R1 requires the larger Deligne, embedding, and nontrivial Weil-restriction
cone; R3--R5 do not discharge a spine premise; R7 is downstream. The generic
Shimura morphism cannot be constructed from the current arbitrary
`ModelGeometryBoundary`, but the arithmetic base map required underneath it
had a ready mathematical injectivity theorem and was selected.

Mathematical progress:

* `ReflexNumberField.ringOfIntegersHom_injective` proves that an inclusion of
  actual reflex subfields induces an injective map on their actual rings of
  integers. The proof reduces equality to the injective intermediate-field
  inclusion; no faithful-flatness or field-map hypothesis is supplied.
* `ReflexPrimeDatum.localizationHom_injective` proves that localization at a
  prime and a prime above it preserves this injectivity. It uses the actual
  prime-complement containment coming from `LiesOver` and Mathlib's
  localization injectivity theorem.
* `CorrectedPreabelianTransferData.localizationHom_injective` specializes the
  result to the exact `O_(v) → O_(v₂)` map used to form
  `baseModelOverTargetPrime` in the Target-M production carrier.

Exact current production frontier: construct the actual target generic
Shimura morphism `g : Sh(G₂,X₂)/H₂p → M_{O_(v₂)}` induced by `targetToBase`,
the reflex-field inclusion, and level compatibility. The integral base map is
now proved injective, and target relative normalization is already constructed
from `g`. The remaining genuine Va3/Va6 content is the open-and-closed
component, pro-etale factorization, and EP/ICM transfer for that constructed
normalization.

Failed approaches / constraints worth remembering: an attempted direct lift
of `localizationHom` to
`FractionRing O_(v) → FractionRing O_(v₂)` is mathematically standard, but the
current imports select two non-definitionally-equal algebra structures on the
fraction field of an `AtPrime` localization: Mathlib's special
`instAlgebraAtPrimeFractionRing` and the generic Ore-localization algebra.
Using the Ore instances constructs the lift but does not typecheck against
`ICMGeometry.genericInclusion`, which uses the special instance. Do not solve
this with ad hoc casts or allow this Lean-engineering issue to monopolize the
project; retain the proved local-ring injectivity and choose a canonical
fraction-field comparison representation only when directly integrating the
generic Shimura map.

Exact next mathematical action: perform the next global rescan. If R6 remains
highest leverage, formulate the minimal actual functoriality datum of generic
Shimura varieties (an actual generic scheme morphism compatible with the
actual reflex-field generic-base map and hyperspecial levels), and prove the
target `GenericToModelMap` by composing it with the base model's actual
generic-fibre identification. Do not place the final normalization, component,
pro-etale, or ICM conclusion in that datum. If the required generic-base map
remains blocked by the `AtPrime` fraction-instance collision after a distinct
canonical-equivalence representation, rescan R1/R2A rather than adding a
theorem-shaped wrapper. R6 remains globally highest leverage at this
checkpoint.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean` and targeted build of
`RequestProject.Vasiu.TargetMSpine` and `RequestProject.Vasiu.R6Regression`
(8061 jobs). Target M is not complete, no indispensable human input is
required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: complete reflex-prime arithmetic base square)

This checkpoint supersedes all older active-objective text. A fresh global
R1--R7 rescan again selected R6: `Va3Lemma623TransferTheorem` remains the sole
literal missing premise of `TargetMSpine`; R2A is production-connected but
augmentative, R1 has a larger construction cone, R3--R5 have no shorter
supplier edge, and R7 is downstream.

Mathematical progress: the reflex-field inclusion and prime lying-over
relation now construct the injective local map, the actual fraction-field map,
and their complete commutative arithmetic base square. The canonical
`ReflexPrimeDatum.localFractionEquiv`, `fractionRingHom`, and
`fractionRingHom_algebraMap` prove the generic map from localization
mathematics. `genericLocalizationHom`, `genericBaseMap`,
`genericBaseMap_compat`, and `arithmeticBaseMap` expose the result through the
existing `ICMBaseChange.ArithmeticBaseMap` production API.

The earlier Lean-only obstruction is closed. Overriding Mathlib's special
`AtPrime` fraction algebra with the generic Ore algebra failed because the
inferred maps were not definitionally equal. The successful construction
conjugates through canonical fraction-field equivalences and unfolds the
distinguished algebra map only at the compatibility boundary. Do not revive
global instance overrides or ad hoc casts.

Exact production frontier: construct/translate the generic Shimura scheme
morphism induced by `targetToBase` and level compatibility over
`D.arithmeticBaseMap`. `ModelGeometryBoundary` currently chooses its generic
Shimura varieties independently and has no datum-level functoriality, so this
is genuine missing source mathematics. Once available, combine it with the
base model's generic-fibre ICM isomorphism and
`ICMBaseChange.baseChangeGenericIso` to construct the target
`GenericToModelMap`, removing `g` from the output of
`Va3Lemma623TransferTheorem`. Target relative normalization is already
internal. The remaining Va3/Va6 content is exactly the open-and-closed
component, pro-etale factorization, and EP/ICM transfer along the central
derived isogeny.

Exact next mathematical action: add the minimal generic-Shimura
functoriality carrier—an actual scheme morphism over `D.genericBaseMap` with
only the QC/QS facts normalization needs—and construct the generic-to-model
map through canonical generic-fibre base change. Do not include open/clopen,
pro-etale, normalization, extension-property, or ICM conclusions. R6 remains
globally highest leverage; if this needs a major absent Shimura-variety theory
rather than a faithful source translation, record that source boundary and
rescan R2A/R1.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean` and targeted build of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8064 jobs). `git diff --check` is clean.
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: target generic morphism constructed from Shimura functoriality)

This checkpoint supersedes all older active-objective text. A required fresh
global R1--R7 scan was performed both before work and after closing the new
production edge. R6 remains globally highest leverage because
`Va3Lemma623TransferTheorem` is the sole literal mathematical premise of
`TargetMSpine`. R2A's quotient-indexed chain is connected but its remaining
Hodge-model comparison only augments an already supplied spine input and is a
source-specific boundary. R1 still has the larger Deligne/embedding/nontrivial
Weil-restriction cone; R3--R5 have no shorter supplier into the endpoint; R7
is downstream.

Target mathematical claim completed in this cycle: the target generic
morphism used for normalization is forced by functoriality of Shimura
varieties under `(G₂,X₂) → (G,X)`, base extension
`E(G,X) → E(G₂,X₂)`, and the generic-fibre clause of the base integral
canonical model; it is not an existential output of Va3 Lemma 6.2.3.

Mathematical progress:

* `GenericShimuraBaseChangeMap` faithfully represents the source
  functoriality as an actual QC/QS morphism
  `Sh(G₂,X₂) → Sh(G,X) ×_{Spec K} Spec K₂` over `Spec K₂`. It contains no
  integral-model, normalization, component, pro-etale, EP, or ICM conclusion.
* `CorrectedPreabelianTransferData.targetGenericToBaseChange` composes that
  map with `ICMBaseChange.baseChangeGenericIso`, the canonical base change of
  the already-proved ICM identification `M_K ≅ Sh(G,X)`, and the actual
  generic-fibre projection. This constructs the QC/QS morphism
  `g : Sh(G₂,X₂) → M_{O_(v₂)}` used by scheme normalization.
* `targetGenericToBaseChange_over` proves that this constructed `g` is over
  the actual generic inclusion `Spec K₂ → Spec O_(v₂)`.
* `Va3Lemma623TransferTheorem` no longer returns or chooses `g`. Its
  `genericFunctoriality` field is the precise source-level input, and all
  normalization/component conclusions are indexed by the canonically
  constructed `D.targetGenericToBaseChange genericFunctoriality`.
* The represented reflexive model constructs its functoriality morphism as
  the inverse of the pullback projection and proves that the resulting generic
  morphism equals the previously verified reflexive one. Its fully proved
  transfer theorem therefore survives the sharpened production boundary.
* `targetNormalizationMorphism_integral` proves that the resulting canonical
  target normalization morphism is integral before invoking Va3; this
  hypothesis-free algebraic part is no longer residual source work.

Exact current production frontier: prove/translate the remaining source
content of Va3 Lemma 6.2.3 / Va6 Prop. 2.4.3 for the now-fixed generic
morphism and normalization. The first source input is actual generic Shimura
functoriality for the carried map of Shimura pairs and compatible
hyperspecial levels. After it, the genuine transfer theorem is exactly:
selection of the open-and-closed component of `M_{O_(v₂)}` under the central
derived isogeny, factorization of the constructed integral normalization
through that component as a Vasiu pro-etale cover, and transport of the
healthy-regular extension property establishing the target ICM. The target
generic morphism, normalization object, normalization witness, integrality,
arithmetic base square, and base-changed source-cover geometry are internal.

Failed approaches worth remembering: the earlier `AtPrime`/Ore global
instance override is closed and must not be reopened. During the new proof,
QC/QS inference did not traverse the threefold composite automatically; the
successful proof installs the proved QC/QS generic inclusion locally, obtains
the generic-fibre projection properties by base change, and then composes.
The generic-fibre compatibility proof required explicit associativity and
the inverse form of `baseChangeGenericIso_over`; ad hoc casts were unnecessary.

Exact next mathematical action: translate the source theorem giving generic
Shimura functoriality from the actual map of Shimura pairs and level
containment, or, if the repository's deliberately external
`ModelGeometryBoundary` makes that construction require a major theory of
canonical Shimura varieties, retain this precise source boundary and attack
the next internal prerequisite of the Va3 component theorem: derive the
open-and-closed component/pro-etale factorization from an actual finite étale
generic central-isogeny morphism, then transport EP on that fixed
normalization. Do not add a conclusion-shaped transfer wrapper. R6 remains
globally highest leverage; rescan R2A/R1 if the next R6 step proves to require
the whole absent Shimura-variety construction rather than a local source
translation.

Verification passed: direct Lean checks of
`CorrectedPreabelianTransferSourceData.lean`; targeted downstream builds of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8064 jobs); and `git diff --check`.
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: reflex-prime extension proved faithfully flat)

This checkpoint supersedes all older active-objective text. A fresh global
R1--R7 rescan was performed because the preceding cycle closed construction
of the target generic morphism and reached the generic-Shimura source
boundary. R6 remains globally highest leverage: its transfer theorem is the
sole literal premise of `TargetMSpine`. R2A's remaining comparison has strong
reductions to a common integral ambient and compatible generic fibres, but
still requires source-specific Hodge immersion/rational comparison data and
only augments a supplied spine input. R1's Deligne/embedding/Weil cone is
larger; R3--R5 do not supply the spine premise; R7 is downstream.

Target mathematical claim completed: the actual extension of local reflex
rings `O_(v) → O_(v₂)` is faithfully flat, and therefore its morphism on
spectra is flat and surjective. This is the arithmetic base-change property
used in the Va3 open-component and extension-property arguments; it is now a
theorem rather than a future source assumption.

Mathematical progress:

* `CorrectedPreabelianTransferData.localizationAlgebra` installs the algebra
  structure defined by the constructed localized ring homomorphism.
* `localizationAlgebra_flat` uses injectivity to prove torsion-freeness of
  `O_(v₂)` over `O_(v)`, then applies torsion-free iff flat over the source
  Dedekind domain/DVR.
* `localizationHom_isLocalHom` proves that the prime-induced map is local.
* `localizationHom_faithfullyFlat` combines flatness and locality for the two
  local rings.
* `arithmeticBaseMap_flat` and `arithmeticBaseMap_surjective` transport the
  result to the exact scheme morphism carried by `D.arithmeticBaseMap`.

Failed approach worth remembering: asking typeclass search directly for
`Module.Flat O_(v) O_(v₂)` followed a costly algebra-instance path through the
two rings of integers and timed out. The successful proof explicitly applies
`IsDedekindDomain.flat_iff_torsion_eq_bot` after establishing
`Module.IsTorsionFree`; do not return to unconstrained flatness synthesis.
The scheme result uses `HasRingHomProperty.Spec_iff` and the faithfully-flat
Spec characterization.

Exact production frontier: prove/translate the residual Va3 Lemma 6.2.3 / Va6
Prop. 2.4.3 component and EP theorem for the fixed generic morphism and
canonical target normalization. The arithmetic map, its generic companion,
commutative square, injectivity, locality, faithful flatness, and
flat-surjective spectrum map are internal. Generic Shimura functoriality
remains a genuine source input because `ModelGeometryBoundary` deliberately
does not construct Shimura varieties. Beyond it, the residual source content
is the open-and-closed component, pro-etale factorization, and target EP/ICM
transport under the central derived isogeny.

Exact next mathematical action: prove the cartesianness of
`D.arithmeticBaseMap`, namely
`Frac(O_(v₂)) ≅ O_(v₂) ⊗_{O_(v)} Frac(O_(v))`, using the finite algebraic
extension of number fields and the chosen prime lying over the base prime.
This is the remaining arithmetic hypothesis needed by
`ICMBaseChange.hasExtensionProperty_baseChange`. Then apply the existing EP
base-change theorem with the source's healthy-regular test-class comparison.
If this tensor-product identification requires a major missing integral-number-
field finiteness development, retain that exact boundary and rescan the
independent R2A common-generic-fibre comparison rather than adding an
assumption-shaped adapter. R6 remains globally highest leverage.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean`, targeted downstream builds of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8064 jobs), and `git diff --check`.
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: arithmetic cartesianness and narrowed EP ascent)

This checkpoint supersedes all older active-objective text. A fresh global
R1--R7 frontier rescan was performed before work and again after closing the
cartesian arithmetic square. R6 remains globally highest leverage because
`Va3Lemma623TransferTheorem` is still the sole literal premise of
`TargetMSpine`, and the work below is on its production prerequisites. R2A is
connected but its Hodge-model comparison is likewise source-specific and only
augments an already supplied spine input; R1 has a substantially larger
construction cone; R3--R5 have no direct supplier edge; R7 is downstream.

Target mathematical claim completed: for the chosen reflex-field inclusion
and prime lying over it, the arithmetic square

`Spec Frac(O_(v₂)) → Spec O_(v₂)`

over

`Spec Frac(O_(v)) → Spec O_(v)`

is cartesian. This includes the case where the base prime splits upstairs;
no unjustified module-finiteness claim for the singled-out localized factor
is used.

Mathematical progress:

* `ReflexNumberField.ringOfIntegersHom_finite` proves finiteness of the full
  extension of rings of integers by restriction of scalars.
* `exists_ne_zero_dvd_ringOfIntegersHom` uses the integral norm to show that
  every nonzero target algebraic integer divides the image of a nonzero
  source algebraic integer.
* `ReflexPrimeDatum.exists_ne_zero_dvd_localizationHom` transports this to
  the chosen prime localizations, including denominators.
* `fractionRing_isLocalization_map_nonZeroDivisors` turns this divisor
  cofinality into the universal localization statement saying that inverting
  source nonzeros in `O_(v₂)` already gives `Frac(O_(v₂))`.
* `fractionRing_isPushout` applies the localization pushout theorem to the
  actual local and fraction-field maps.
* `CorrectedPreabelianTransferData.arithmeticBaseMap_cartesian` applies
  contravariant `Spec` to obtain exactly
  `ICMBaseChange.IsCartesian D.arithmeticBaseMap`.
* EP ascent was mathematically sharpened:
  `hasExtensionProperty_baseChange_of_restrict` shows that ascent uses only
  the restriction clause for healthy-regular test schemes. The prior
  `hasExtensionProperty_baseChange` remains as a corollary of the complete
  three-clause package used by descent.
* `baseModelOverTargetPrime_extensionProperty` connects the new cartesian
  theorem to the actual R6 ambient model. It proves target-test-class EP for
  `M_{O_(v₂)}` from exactly the one source clause that a target
  healthy-regular test scheme remains healthy regular after restriction to
  `O_(v)`. The irrelevant `ascend` and `doubleAscend` assumptions have been
  removed from this production edge.

Failed approaches worth remembering: Mathlib selects a distinguished
`AtPrime` fraction algebra in statements specialized to prime localizations,
whereas `Localization.isLocalization` uses the Ore algebra. Direct instance
synthesis and an attempted equality cast failed. The successful proof states
the localization/pushout layer with the Ore algebra explicitly and uses the
already proved `fractionRingHom_algebraMap` compatibility at the ring-square
boundary. Do not introduce a global instance override. Also, the pullback
returned by `isPullback_SpecMap_of_isPushout` already has the orientation of
`ICMBaseChange.IsCartesian`; applying `.flip` gives the wrong square.

Exact current production frontier: the internal arithmetic prerequisites for
Va3 6.2.3 EP ascent are complete: injectivity, faithful flatness,
flat-surjective spectrum map, generic compatibility, and cartesianness are all
proved. The first remaining EP input is now the genuine source assertion
that Vasiu's target healthy-regular test schemes stay healthy regular after
restriction along `O_(v) → O_(v₂)`. `ModelGeometryBoundary` deliberately
stores an arbitrary test-class predicate and therefore cannot prove this
source-specific fact from its current data. After this restriction theorem,
the ambient target-prime model has EP by the compiled production theorem.
The remaining Va3/Va6 content is then selection of the open-and-closed
component for the fixed generic central-isogeny morphism, pro-etale
factorization of the canonical target normalization through it, and transfer
of EP/ICM to that normalization.

Exact next mathematical action: translate Vasiu's healthy-regular restriction
argument into an actual theorem for the target and base test classes carried
by `ModelGeometryBoundary`, and feed it directly to
`baseModelOverTargetPrime_extensionProperty`. If the arbitrary boundary makes
that impossible without first formalizing the missing definition of healthy
regularity, record that genuine source boundary and rescan the independent
R2A descended-group/Hodge-model comparison rather than adding another
assumption-shaped adapter. R6 remains globally highest leverage at this
checkpoint because this clause feeds the sole TargetMSpine premise directly.

Verification passed: direct Lean checks of
`ICMExtensionPropertyBaseChange.lean` and
`CorrectedPreabelianTransferSourceData.lean`; targeted builds of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8068 jobs). Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: reflex-prime fpqc descent instantiated)

This checkpoint supersedes all older active-objective text. Because the prior
cycle closed arithmetic cartesianness and reached the healthy-regular source
boundary, a fresh global R1--R7 rescan was performed before selecting work.
R6 remains the only direct supplier of the literal
`Va3Lemma623TransferTheorem` premise of `TargetMSpine`. Its healthy-regular and
open-component claims are now genuine source boundaries, not Lean gaps:
`HealthyRegularTestClass.IsHealthyRegular` is deliberately an arbitrary
predicate because abelian schemes are absent, and
`GenericShimuraBaseChangeMap` carries only a QC/QS morphism, not the finite
etale/component theorem. R2A is independently source-bounded because its AE.3
datum and the Hodge integral model are unrelated carriers; R1 has the larger
Shimura/embedding/Weil construction cone; R3--R5 currently augment rather
than discharge the spine premise; R7 is downstream.

Mathematical progress: the actual reflex-prime arithmetic morphism is now an
effective affine fpqc cover, not merely separately flat and surjective.

* `arithmeticBaseMap_isAffineHom` proves that
  `Spec O_(v₂) → Spec O_(v)` is affine.
* `arithmeticBaseMap_quasiCompact` derives quasi-compactness, so together with
  the previously proved flatness and surjectivity the map has the standard
  fpqc cover properties.
* `arithmeticBaseMap_descendsMorphisms` instantiates the repository's proved
  general-target fpqc descent theorem on this exact production morphism. For
  every scheme `Z`, every morphism `Spec O_(v₂) → Z` satisfying the
  equality on the actual double overlap descends uniquely to
  `Spec O_(v) → Z`. This removes morphism descent as a possible future
  assumption in the Va3 component comparison.

No generic fpqc adapter or audit gate was introduced: the theorem is about
`D.arithmeticBaseMap.baseMap` itself and directly consumes the already proved
faithful-flatness mathematics. No materially different Lean representation
failed in this cycle.

Exact current production frontier: all internal arithmetic inputs for the R6
base-change/component argument are now proved on the production map:
injectivity and locality of the local-ring map, faithful flatness,
flat-surjective-affine/quasi-compact spectrum map, the compatible generic map,
cartesianness, EP ascent from the single healthy-restriction clause, and
effective fpqc descent of arbitrary morphisms. What remains is source
mathematics not implied by the current carriers:

1. the healthy-regular restriction theorem for the actual Vasiu test classes;
2. finite-etale/component behavior of the actual generic Shimura morphism
   induced by the central derived isogeny and level containment;
3. the resulting open-and-closed component and pro-etale factorization of the
   canonical target normalization; and
4. transport of EP/ICM to that normalization.

Exact next mathematical action: translate the source's finite-etale generic
Shimura theorem for the carried central-derived-isogeny morphism and use it,
together with restricted purity/normalization and the newly instantiated fpqc
descent theorem, to construct the open-and-closed component and its descent.
Do not try to derive this from the present QC/QS carrier, and do not add a bare
open-component or final-transfer proposition. If formalizing that source
Shimura theorem requires the whole missing Shimura-variety construction,
record that boundary and rescan the independent R2A represented-Hodge
comparison or R3 tangent-surjectivity theorem rather than expanding R6
infrastructure. R6 remains globally highest leverage, but it is now at a
genuine source theorem rather than an internal arithmetic obstruction.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean`; targeted builds of
`RequestProject.Vasiu.TargetMSpine`, `RequestProject.Vasiu.R6Regression`, and
`RequestProject.Vasiu.R7Regression` (8068 jobs); and `git diff --check`.
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: production R3 `D_Messing` finite freeness closed)

This is the newest authoritative checkpoint. The full proof inventory and
failed-route record are in the immediately preceding checkpoint titled
"R3 `D_Messing` finite freeness proved"; that checkpoint appears earlier in
this append-only file because later historical checkpoints were already
present.

Fresh global rescan result: R6 is still the only literal supplier into
`TargetMSpine`, but its healthy-regular and finite-etale/component steps are
genuine missing source theorems under the present carriers. R2A still lacks
the source comparison between the quotient-indexed descended group and the
Hodge integral model. R3 was therefore the highest-leverage executable
internal branch.

Mathematical progress: `I/I^2` is now proved finite for a noetherian augmented
coordinate algebra; its dual is proved finite over a noetherian base; locally
finite presentation of a group gives finite intrinsic Lie tangent through an
affine identity chart. Applied to the fppf Messing projection followed by the
smooth abelian structure map, this proves
`ActualHodgeMethodICarrier.dMessing_freeFinite` with no tangent-surjectivity
or projection-smoothness input. The result is exposed by
`actual_hodge_method_r3_dMessing_is_freeFinite`.

Exact production frontier: finite freeness of the actual R3
`D_Messing = Lie(E)^dual` carrier is closed. R3 Lie-dual base change still
requires universal-extension base change, intrinsic Lie base change, and
enough projectivity/freeness to commute dual with base change. R6 remains the
globally most direct frontier but source-bounded; R2A remains independently
source-bounded.

Exact next mathematical action: because a major R3 theorem just closed,
rescan R1--R7 again. First test whether finite `Lie(E)` removes a genuine
hypothesis from the R3 base-change chain without projectivity; compare that
against the smallest source-faithful R6 finite-etale generic-Shimura theorem
and the R2A descended-group/Hodge-model comparison. Do not introduce a bare
comparison or descent assumption.

Verification passed for the two new crystalline files,
`ActualHodgeMethodI`, `R3Regression`, and `TargetMSpine` (up to 8114 jobs),
with `git diff --check` clean. Target M is not complete, no indispensable
human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: R3 finite-free Lie boundary removed)

This is the newest authoritative checkpoint. Because the preceding cycle
closed finite freeness of `D_Messing`, a fresh global R1--R7 rescan was
performed before continuing R3. R6 remains the most direct dependency path
into `TargetMSpine`, but its healthy-regular restriction and generic
finite-etale/component arguments require source relationships absent from the
current arbitrary predicate and QC/QS morphism carriers. R2A likewise lacks
the source-specific comparison between its descended group and the Hodge
integral model. R1 has a larger construction cone, R4--R5 are later
structures, and R7 is downstream. R3 again contained the strongest executable
internal mathematical theorem with an existing production consumer.

Mathematical progress: the intrinsic Lie algebra of every Messing extension
of the actual abelian scheme is now finite free over the Target-M local ring,
without tangent-surjectivity.

* `AffineIdentityChart.lieTangent_isTorsionFree` proves intrinsic Lie tangent
  torsion-freeness over a domain by embedding it, through the proved affine
  identity-chart equivalence, into the dual of the chart cotangent module.
* The preceding locally-finite-presentation theorem supplies finite
  generation. Since the Target-M localized number ring is a PID, finite plus
  torsion-free gives free.
* `ActualHodgeMethodICarrier.messingLie_freeFinite` proves this for every
  Messing extension of the carried abelian scheme;
  `lieMessing_freeFinite` specializes it to the production extension, and
  `lieAndDMessing_freeFinite` packages the now-unconditional finite-free
  assertions for both `Lie(E)` and `D_Messing`.
* `actual_hodge_method_r3_dMessing_base_change_of_named_inputs` no longer
  accepts a finite-free boundary. It derives the required instances for the
  chosen universal extension from `messingLie_freeFinite`. The obsolete
  `LieFiniteFreeBoundary` declaration was removed, and the production result
  is exposed by `actual_hodge_method_r3_lieMessing_is_freeFinite`.

Exact current production frontier: all R3 finite-generation and freeness
inputs for `Lie(E)` and `D_Messing` are closed. The actual R3 Dieudonne
base-change handoff now has exactly two genuine mathematical comparison
inputs: (1) universal Messing vector extension commutes with the specified
base change, and (2) intrinsic Lie tangent commutes with that base change.
The scan of `LieTangentBaseChange.lean` and the available cotangent API showed
that neither follows merely from the new finite-free result: a proof must
establish the actual conormal/cotangent base-change comparison (or first prove
smoothness of the Messing total space and its standard Lie base-change
theorem). The repository has smoothness after the projection's self-pullback
but no compiled fpqc smoothness-descent theorem on this path. No comparison or
descent assumption was added.

Exact next mathematical action: perform another global rescan because this
cycle removed a production boundary. If R3 remains the strongest executable
branch, formalize smoothness of a Messing projection by fppf descent from its
proved torsor self-pullback, then prove the affine identity-chart cotangent
base-change equivalence and identify it with `lieTangentBaseChange`; this
would discharge the second remaining R3 comparison. Compare that cone against
the direct but source-heavy R6 finite-etale generic-Shimura theorem and the
R2A descended-group/Hodge-model comparison before committing. R6 remains
globally highest leverage by dependency, while R3 was highest leverage among
currently encoded mathematical relationships.

Verification passed: targeted builds of
`RequestProject.Crystalline.LieTangentAffineComparison`,
`RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and
`RequestProject.Vasiu.TargetMSpine` (up to 8114 jobs), plus
`git diff --check`. Target M is not complete, no indispensable human input is
required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: Messing total-space flat/LFP geometry proved)

This is the newest authoritative checkpoint. A fresh global R1--R7 rescan was
performed because the previous cycle removed the R3 finite-free boundary. R6
remains the sole direct supplier of the literal `TargetMSpine` transfer
premise, but its next healthy-regular and generic finite-etale/component
claims require source relationships absent from the current carriers. R2A
likewise remains at the absent descended-group/Hodge-model comparison. R1 has
a larger missing construction cone, R4--R5 are later structures, and R7 is
downstream. R3 remained the highest-leverage branch with an encoded
mathematical relationship and an immediate production consumer.

Mathematical progress: the exact geometric hypothesis for Messing's intrinsic
Lie base-change theorem is now proved on the production object.

* `MessingVectorExtension.totalSpace_flat` proves that `E -> S` is flat when
  `A -> S` is flat: `E -> A` is the carried fppf projection and the
  over-category structure equation identifies the composite with `E -> S`.
* `totalSpace_locallyOfFinitePresentation` proves the analogous local finite
  presentation theorem, and
  `totalSpace_flat_and_locallyOfFinitePresentation` packages the two source
  properties without adding a boundary.
* Since the carried abelian scheme is smooth, hence flat and locally finitely
  presented, `ActualHodgeMethodICarrier.messingTotalSpace_flat_and_locallyOfFinitePresentation`
  applies these theorems to the actual Target-M Messing extension.
* The finite-free proofs now consume the general total-space LFP theorem
  rather than reproving the composition locally. R3 regression exposes the
  production result as `actual_hodge_method_r3_totalSpace_flat_lfp`.
* `LieTangentBaseChange.lean` no longer incorrectly says the flat/LFP
  hypothesis is unavailable. Its remaining boundary is accurately narrowed
  to the cotangent/base-change theorem and identification with the already
  constructed natural semilinear tangent map.

Global comparison and failed route: no fpqc descent instance for `Smooth` was
found in the pinned Mathlib. The repository proves that the Messing projection
becomes smooth after its fppf self-pullback, but turning that into global
smoothness would require formalizing smoothness descent itself. This was not
introduced as an assumption. The weaker flat/LFP conclusion follows directly
from composition and is already sufficient for the source formulation of
Messing's Lie base-change theorem. Universal-vector-extension base change is
independently not formal from the present universal property: preservation of
universality under scalar extension is the actual Messing Ext/base-change
theorem.

Exact current production frontier: R3 finite freeness and the flat/LFP
geometry of the total space are complete. The actual Dieudonne base-change
handoff still has exactly two genuine comparison inputs:

1. `UniversalVectorExtensionBaseChangeStatement`, requiring Messing's theorem
   that the universal vector extension is preserved by the specified base
   change;
2. `LieTangentIsBaseChangeStatement`, whose geometric flat/LFP hypotheses are
   now proved on the production total space, leaving the actual
   conormal/cotangent base-change proof and compatibility with
   `lieTangentBaseChange`.

Exact next mathematical action: after the required next global rescan, if R3
remains the strongest executable branch, prove the affine augmented-algebra
base-change theorem for `I/I^2` under the flat finitely presented group
hypothesis, dualize it using the now-proved finite-free Lie module, transport
through affine identity charts before and after base change, and prove that
the resulting isomorphism has underlying map `lieTangentBaseChangeRestrict`.
That discharges the second remaining R3 comparison rather than wrapping it.
Compare this proof cone against the direct R6 finite-etale generic-Shimura
source theorem and the R2A descended/Hodge comparison before committing. R6
remains globally highest leverage by dependency; R3 remains highest leverage
among currently encoded mathematical prerequisites.

Verification passed: targeted builds of
`RequestProject.Crystalline.MessingVectorExtension`,
`RequestProject.Crystalline.LieTangentBaseChange`,
`RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and
`RequestProject.Vasiu.TargetMSpine` (up to 8114 jobs), plus
`git diff --check`. Target M is not complete, no indispensable human input is
required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: smoothness descent is the exact R3 geometric frontier)

This is the newest authoritative checkpoint and supersedes the preceding
checkpoint's claim that flatness plus local finite presentation suffices for
the source Lie-base-change theorem. A fresh global R1--R7 scan was performed.
R6 remains the shortest literal dependency path into `TargetMSpine`, but the
healthy-regular restriction and generic finite-etale/component Shimura steps
still need source relationships absent from their present carriers. R2A
remains at the source-specific comparison between the quotient-indexed
descended group and the Hodge integral model. R1 has a substantially larger
construction cone, R4--R5 remain later structures, and R7 is downstream. R3
was therefore still the strongest executable internal branch, although this
cycle located a genuine source theorem at its next edge.

Mathematical progress retained and integrated:

* `MessingVectorExtension.totalSpace_flat` proves `E -> S` flat by composing
  the carried fppf torsor projection `E -> A` with the flat abelian structure
  map and using the over-category structure equation.
* `totalSpace_locallyOfFinitePresentation` proves the corresponding local
  finite-presentation result, and
  `totalSpace_flat_and_locallyOfFinitePresentation` packages both.
* `ActualHodgeMethodICarrier.messingTotalSpace_flat_and_locallyOfFinitePresentation`
  specializes this geometry to the Target-M production extension, and
  `actual_hodge_method_r3_totalSpace_flat_lfp` exposes it on the R3 production
  path. The existing finite-free proofs now reuse the general total-space LFP
  theorem.

Crucial correction and failed route worth remembering: flatness plus finite
presentation does **not** imply arbitrary Lie base change. The finite flat
finitely presented group scheme `mu_p` over `Z` is a counterexample: its Lie
algebra jumps after reduction modulo `p`. Therefore the contemplated direct
`I/I^2` base-change proof under only flat/LFP hypotheses was rejected on
mathematical grounds before adding a false theorem. Smoothness (or an
equivalent stronger hypothesis) is needed. The Messing projection is a torsor
under a smooth vector group and the repository already proves it smooth after
its fppf self-pullback, but the pinned Mathlib contains no applicable fpqc
descent theorem for `Smooth`. The comments in `MessingVectorExtension`,
`ActualHodgeMethodI`, `R3Regression`, and `LieTangentBaseChange` were corrected
to record this distinction.

Exact current production frontier: the Target-M Messing total space is proved
flat, locally finitely presented, and finite-free on both the Lie and dual Lie
carriers. The R3 Dieudonne base-change handoff still has two independent
source-mathematical inputs:

1. prove that the vector-group torsor projection is smooth by fppf descent
   from `smooth_selfPullback_snd`, hence that its composite total space is
   smooth, and then prove/identify the smooth cotangent Lie-base-change map;
2. prove Messing's Ext/base-change theorem showing that the universal vector
   extension remains universal after the specified scalar extension.

Exact next mathematical action: perform the required global rescan on the
next cycle. If R3 remains the best executable branch, formalize the minimal
fpqc descent theorem for smooth morphisms needed by a torsor under a smooth
vector group (or a direct smoothness theorem for such torsors), apply it to
the Messing projection and its total space, and only then use smooth
cotangent base change to discharge `LieTangentIsBaseChangeStatement`. Do not
retry flat/LFP-only conormal base change. Compare this source-theorem cone
against R6's direct finite-etale generic-Shimura theorem and R2A's descended
group/Hodge-model comparison. R6 remains globally highest leverage by direct
dependency; R3 remains the most developed internal production cone, but is
now also source-bounded at smoothness descent.

Verification passed for
`RequestProject.Crystalline.MessingVectorExtension`,
`RequestProject.Crystalline.LieTangentBaseChange`,
`RequestProject.Vasiu.R3Regression`, and
`RequestProject.Vasiu.TargetMSpine` (8114 jobs), with `git diff --check`
clean. Target M is not complete, no indispensable human input is required,
and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: R2A integral comparison assumption removed from the production handoff)

This is the newest authoritative checkpoint. Because the preceding cycle
reached the genuine R3 smoothness-descent boundary, a fresh global R1--R7
frontier scan was performed before selecting work. R6 still has the shortest
literal path to the conclusion of `TargetMSpine`, but its healthy-regular
restriction and finite-etale/component transfer require source semantics not
present in the arbitrary test-class and QC/QS carriers. R3 remains a developed
production cone, but its next two steps are the substantial fpqc descent of
smoothness for a vector-group torsor and Messing's Ext/base-change theorem.
R1 has a larger construction cone and R4--R5/R7 are later or downstream. The
scan found that R2A's already-proved uniqueness of flat schematic closure made
a smaller, source-faithful production improvement immediately available.

Mathematical progress: the quotient-indexed R2A handoff no longer assumes an
integral comparison isomorphism between the AE.3 descended group and the Hodge
integral model.

* `TargetMAE3Attachment.quotientIndexed_genericFibre_handoff_keeps_target_endpoint`
  places the two flat models in the same integral linear ambient, takes only
  an isomorphism from the AE.3 generic fibre to the already-carried rational
  Hodge group and compatibility of the two generic immersions, and produces
  both the literal `TargetMConclusion` and reductivity of the constructed AE.3
  group.
* The proof passes through
  `ofQuotientIndexedGenericFibreToHodgeGroup`: the Hodge model's existing
  generic-fibre comparison builds the rational comparison of the two models;
  equality of their generic Hopf kernels and flat schematic-closure uniqueness
  then construct the integral comparison. Thus no equality of integral Hopf
  kernels and no integral isomorphism is supplied by the caller.
* `quotient_indexed_generic_fibre_handoff_keeps_target_endpoint` in
  `R2ARegression` verifies this source-shaped theorem on the production API.
  The older direct-integral-comparison handoff remains available only as the
  lower-level compatibility theorem.

Exact current production frontier: R2A descent, reductivity, flat schematic
closure uniqueness, and passage from compatible generic fibres to the
integral comparison are complete. The remaining R2A source data are now
precisely:

1. the integral action/closed immersion of the Hodge model on its good lattice
   into the same transported `GL` used by quotient-indexed AE.3;
2. the rational identification of the AE.3 generic fibre with
   `hodgeCover.coverGroup`;
3. compatibility of those two rational immersions.

These are the source-specific representation comparison itself; they are no
longer obscured by an additional integral-isomorphism assumption. R6 remains
globally highest leverage by direct dependency but source-bounded. After this
edge R2A is competitive with R3: R2A needs the explicit source representation
identifications above, while R3 needs fpqc smoothness descent and Messing
Ext/base change.

Failed/avoided approaches worth remembering: do not return to the legacy
common-base AE.3 pilot or to ambient effectivity, which are closed. Do not try
to infer the Hodge lattice action from pointwise injectivity of the rational
symplectic embedding: the current carrier does not contain the integral
action map. On R3, do not retry flat/LFP-only Lie base change; `mu_p/Z` rules
it out. A possible exact-sequence shortcut was checked, but surjectivity of
`d(E -> A)` is itself the same smooth-torsor lifting theorem, so it does not
avoid the source boundary.

Exact next mathematical action: perform the required global rescan because a
major R2A production assumption was removed. If R2A remains best, formalize
the Hodge model's action on the good lattice as an actual closed immersion
into `ActualHodgeSiegelCarrier.latticeIntegralLinearAmbient`, identify that
ambient with `IntegralQuotientIndexedAE3Data.integralAmbientGroup` from the
source module/basis comparison, and then derive the rational compatibility
from the AE.3 generic construction. If those source relationships are not
encoded, compare the minimal formalization cone against R3 fpqc smoothness
descent and the direct R6 component-transfer theorem rather than adding a new
comparison boundary.

Verification passed: `lake env lean` checked the quotient-indexed bridge, and
targeted builds of `RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge` and
`RequestProject.Vasiu.R2ARegression` completed successfully (8150 jobs), and
the downstream `RequestProject.Vasiu.TargetMSpine` build passed (8065 jobs).
`git diff --check` is clean. Target M is not complete, no indispensable human
input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: R3 total-space smoothness reduced to projection descent)

This is the newest authoritative checkpoint. A fresh global R1--R7 rescan was
performed because the preceding cycle removed the integral-comparison
assumption from the R2A production handoff. R6 remains the shortest literal
path into `TargetMSpine`, but its healthy-regular restriction and generic
finite-etale/component transfer still require source semantics absent from the
current arbitrary test-class and QC/QS carriers. R2A now needs the actual
integral Hodge action and the source rational representation comparison, which
are not encoded by its pointwise symplectic embedding. R1 has a larger missing
construction cone, R4--R5 are source-heavy later stages, and R7 is downstream.
R3 therefore supplied the strongest bounded mathematical edge available in
the present types, although its next main theorem remains source-level fpqc
descent.

Mathematical progress: smoothness of the Messing total space over the
Target-M base is no longer an independent geometric boundary.

* `MessingVectorExtension.totalSpace_smooth` proves that if the torsor
  projection `E -> A` is smooth and `A -> S` is smooth, then `E -> S` is
  smooth, by composition and the over-category structure equation.
* `ActualHodgeMethodICarrier.messingTotalSpace_smooth_of_projection_smooth`
  specializes this theorem to the actual Target-M abelian scheme, whose
  structure morphism is already smooth.
* `actual_hodge_method_r3_totalSpace_smooth_of_projection_smooth` records the
  production edge in R3 regression. Thus the future fpqc descent theorem need
  only conclude smoothness of the actual torsor projection; it need not carry
  or assume a second total-space smoothness result.
* The source description in `LieTangentBaseChange.lean` was corrected to say
  smooth group schemes, explicitly retaining the `mu_p/Z` warning against the
  false flat-and-finitely-presented generalization.

Exact current production frontier: the actual Messing projection is an fppf
cover and its self-pullback is proved smooth through the vector-group torsor
isomorphism. The one remaining geometric step is fpqc/fppf descent of
smoothness from
`pullback.snd H.messingExtension.proj H.messingExtension.proj` to
`H.messingExtension.proj.left`. Once that is proved, total-space smoothness is
now automatic. The R3 Dieudonne base-change handoff then still requires (i)
the smooth cotangent/Lie base-change theorem identified with
`lieTangentBaseChangeRestrict`, and independently (ii) Messing's
universal-vector-extension Ext/base-change theorem.

Failed approaches worth retaining: do not retry Lie base change from only
flatness and local finite presentation; `mu_p/Z` is a counterexample. Do not
replace fpqc smoothness descent with a new conclusion-shaped assumption, and
do not use tangent-map surjectivity as a shortcut: its lifting proof is the
same smooth-torsor theorem. On R2A, do not reconstruct an integral action from
pointwise injectivity, and do not reopen the legacy common-base or ambient
effectivity branches.

Exact next mathematical action: perform the required global rescan. If R3
remains the best encoded frontier, formalize the minimal faithfully-flat
descent theorem for smoothness of the Messing torsor projection and apply it
to `smooth_selfPullback_snd`; then invoke the new total-space theorem and prove
smooth cotangent base change with compatibility to the existing natural
tangent map. Compare that proof cone against adding the missing source Hodge
lattice action for R2A and the direct R6 component-transfer theorem. R6
remains globally highest leverage by dependency, while R3 remains highest
leverage among currently encoded mathematical relationships.

Verification passed: targeted builds of
`RequestProject.Crystalline.MessingVectorExtension`,
`RequestProject.Vasiu.ActualHodgeMethodI`, and
`RequestProject.Vasiu.R3Regression` completed successfully (8114 jobs).
Target M is not complete, no indispensable human input is required, and
neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: smooth Lie dualization under base change proved)

This is the newest authoritative checkpoint. A fresh global R1--R7 rescan was
performed because the preceding cycle closed the production edge from
projection smoothness to total-space smoothness and reached fpqc descent as a
genuine source boundary. R6 remains the shortest dependency path into
`TargetMSpine`, but its healthy-regular and finite-etale/component transfer
claims still need source semantics not represented by the current arbitrary
test class and QC/QS carriers. R2A still lacks the actual integral Hodge
lattice action and rational representation comparison maps. R1 has a larger
construction cone, R4--R5 are source-heavy later stages, and R7 is downstream.
R3 remained the strongest frontier with a substantial internal mathematical
subtheorem already expressible in the current types.

Target mathematical claim: for a smooth group over the Target-M PID, Lie
dualization commutes with arbitrary scalar extension. The supporting source
mathematics is Messing's formula `Lie(G) = (e^* Omega^1_{G/S})^dual`, finite
projectivity of the conormal module at a smooth point, the PID structure
theorem, and finite-free dual base change.

Mathematical progress:

* `AugmentedAlgebra.lieAlgBaseChangeToDualTensor` constructs the canonical map
  from `Lie(A)` to the `S`-dual of `S tensor_R omega(A)`, with the generator
  formula sending `f` and `1 tensor x` to `algebraMap R S (f x)`.
* `lieAlgBaseChangeToDualTensor_isBaseChange` proves that this map is an actual
  `IsBaseChange` whenever `omega(A)` is finite free, using Mathlib's finite-free
  dual theorem rather than choosing an unrelated equivalence.
* `omega_freeFinite_of_smooth_pid` proves the finite-free hypothesis from
  smoothness over a PID: smoothness gives finite projectivity, projectivity
  gives torsion-freeness over the domain, and finite torsion-free PID modules
  are free. Consequently
  `lieAlgBaseChangeToDualTensor_isBaseChange_of_smooth_pid` has no module
  assumption.
* `AffineIdentityChart.lieAlgBaseChangeToDualTensor_isBaseChange` transports
  this theorem to every smooth affine identity chart.
* `ActualHodgeMethodICarrier.exists_messingIdentityChart_lieDual_baseChange`
  connects it to the production Messing space: after the single remaining
  projection-smoothness descent step, total-space smoothness supplies an
  affine identity chart whose Lie dualization commutes with every scalar
  extension.

Exact current production frontier: the dualization half of smooth Lie base
change is complete and connected to the actual R3 carrier. The remaining
geometric Lie-base-change work is now precisely to construct the augmented
coordinate algebra of the base-changed affine identity chart, prove its
conormal module is canonically `S tensor_R omega(A)` via Kahler differential
base change, and show that the induced Lie comparison agrees with
`lieTangentBaseChangeRestrict`. Independently, production still needs fpqc
descent of smoothness for the Messing torsor projection before this smooth
chart theorem can be invoked, and Messing's universal-vector-extension
Ext/base-change theorem remains the second R3 input.

Failed/avoided approaches worth remembering: a direct full affine Lie
base-change proof immediately entangles scheme pullback coordinate
identifications, conormal transport, dualization, and intrinsic tangent-map
compatibility. This cycle separated and completed the independent
dualization theorem first; do not reintroduce it as part of the remaining
geometric boundary. Do not retry flat/LFP-only Lie base change (`mu_p/Z`), and
do not encode fpqc smoothness descent as a conclusion-shaped assumption. R2A
still cannot derive an integral action from pointwise rational injectivity.

Exact next mathematical action: perform the required global rescan. If R3
remains the strongest encoded branch, define the scalar extension of an
augmented algebra, identify its augmentation with the base-changed identity
section, and prove the canonical conormal equivalence
`omega(A_S) equiv S tensor_R omega(A)` from
`KaehlerDifferential.tensorKaehlerEquivBase`; compose its dual with the theorem
proved here and verify agreement with the natural intrinsic tangent map. In
parallel priority terms, R6 remains globally highest leverage by dependency,
but R3 remains highest leverage among relationships actually encoded in Lean;
R2A becomes preferable only when the missing Hodge integral representation
map is added to the source carrier.

Verification passed for the targeted builds of
`RequestProject.Crystalline.LieAlgebraAffine`,
`RequestProject.Crystalline.LieTangentAffineComparison`, and the production
`RequestProject.Vasiu.ActualHodgeMethodI` cone. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: augmented scalar extension constructed; conormal comparison representation blocker recorded)

This is the newest authoritative checkpoint. A fresh global R1--R7 rescan was
performed because the preceding cycle completed smooth Lie dualization under
base change. R6 remains the shortest literal path to `TargetMSpine`, but its
healthy-regular and finite-etale/component claims still require mathematical
semantics absent from the current carriers. R2A still lacks the integral Hodge
lattice action and rational representation maps. R1 is a larger construction
cone, R4--R5 are later source-heavy branches, and R7 is downstream. R3
therefore remained the strongest branch with an encoded mathematical next
step, but this cycle also reached a concrete Lean representation obstruction
inside that step.

Mathematical progress:

* `AugmentedAlgebra.baseChange A S` now constructs the actual scalar-extended
  augmented algebra. Its carrier is `S tensor_R A`, and its augmentation is
  the tensor-product map `s tensor a |-> s * algebraMap R S (aug a)`.
* `baseChange_aug_tmul` and `baseChange_aug_includeRight` prove the defining
  formulas on tensor generators and on the canonical copy of `A`.
* `baseChange_aug_surjective` proves the new augmentation is surjective by the
  explicit preimage `s tensor 1`. This supplies the exact surjectivity input
  needed by the conormal exact sequence at the new marked point.
* `baseChange_smooth` proves smoothness of the scalar-extended augmented
  algebra from Mathlib's smooth base-change theorem.
* `augBaseAlgebra` records the mathematically canonical action of `A` on `S`
  through the augmentation, which is the coefficient action required in the
  target conormal module `S tensor_A Omega[A/R]`.

Exact current production frontier: the scalar-extended pointed affine object,
its augmentation formulas, augmentation surjectivity, smoothness, and the
finite-free dualization theorem are complete. The remaining affine geometric
claim is the canonical equivalence
`omega(baseChange A S) equiv S tensor_R omega(A)` (equivalently, identify both
sides with `S tensor_A Omega[A/R]`). After that, its dual must be matched to
`lieTangentBaseChangeRestrict` through affine identity charts. Production also
still independently needs fpqc descent of smoothness for the Messing torsor
projection and Messing's Ext/base-change theorem for the universal extension.

Failed approaches worth remembering: the mathematically natural target-side
proof was attempted by composing (1) `omegaEquivKaehlerBaseChange` for
`baseChange A S`, (2) the inverse of
`KaehlerDifferential.tensorKaehlerEquiv`, and (3)
`AlgebraTensorModule.cancelBaseChange`. Three materially different
elaborations were tried: a single composite, explicitly installed scalar
towers and pushout data, and a split chain of typed intermediate
equivalences. The necessary algebra equalities were proved, including the
two tensor-product scalar maps and augmentation compatibility, but Lean
entered prolonged deterministic typeclass elaboration on the simultaneous
left/right algebra structures. The unfinished equivalence was removed rather
than leaving a noncompiling theorem or adding a conclusion-shaped assumption.
Do not repeat the same composite representation unchanged. The completed
`baseChange` object and formulas remain compiled mathematical progress.

Exact next mathematical action: perform another global rescan because this
cycle spent substantial effort on a Lean-engineering-only representation
obstacle. If R3 remains best, define the canonical semilinear map directly on
augmentation ideals/classes in `Ideal.Cotangent` and prove it is base change
using the already available Kahler equivalences only in the bijectivity proof;
this should avoid exposing both tensor-product algebra structures in the
theorem's result type. If that representation also encounters the same
obstruction, record R3 as temporarily engineering-blocked and switch to the
best independently encoded R1/R4/R5/R6 frontier rather than spending another
cycle on tensor instance alignment. R6 remains globally highest leverage by
dependency; R3 remains highest leverage among currently encoded source
relationships, but only conditionally on the direct cotangent-map
representation avoiding this blocker.

Verification passed for `RequestProject.Crystalline.LieAlgebraAffine` and the
downstream targeted builds of
`RequestProject.Crystalline.LieTangentAffineComparison` and
`RequestProject.Vasiu.ActualHodgeMethodI` (8113 jobs). Target M is not
complete, no indispensable human input is required, and neither marker was
created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: direct conormal comparison constructed and proved surjective)

This is the newest authoritative checkpoint. A fresh global R1--R7 frontier
rescan was performed because the preceding cycle ended at a substantial
Lean-engineering obstacle. R6 is still the shortest literal dependency path
to `TargetMSpine`, but inspection of the production source file confirms that
its next implication is exactly the external Va3 Lemma 6.2.3 / Va6 Proposition
2.4.3 open-and-closed component-selection theorem; the current carriers do not
contain mathematical semantics from which it can be reconstructed. R2A still
lacks the integral Hodge action and rational representation maps required for
the source-specific quotient/Hodge-model comparison. R1 is a larger
construction cone, R4--R5 remain later source-heavy branches, and R7 is
downstream. Consequently R3 remains the globally highest-leverage frontier
with an executable internal mathematical theorem, despite R6's shorter
syntactic path.

Mathematical progress in
`RequestProject/Crystalline/LieAlgebraAffine.lean`:

* `baseChangeAlgebra` and `baseChangeIsScalarTower` install the mathematically
  canonical restriction of scalars on the base-changed coordinate ring.
  `baseChangeIncludeRight` is the corresponding actual `R`-algebra map
  `A -> S tensor_R A`.
* `includeRight_le_comap_baseChange_augIdeal` proves that this map carries the
  original augmentation ideal into the new one.
* `omegaBaseChangeMap` is now the direct canonical map
  `I/I^2 -> I_S/I_S^2`, defined with `Ideal.mapCotangent`, and
  `omegaBaseChangeComparison` is its actual `S`-linear extension
  `S tensor_R omega(A) -> omega(A_S)`. Generator formulas for both maps are
  proved.
* `baseChange_augIdeal_eq_map` proves, from Mathlib's tensor right-exactness
  theorem `Algebra.TensorProduct.lTensor_ker`, that the new augmentation ideal
  is exactly the ideal generated by the image of the old augmentation ideal.
  This is the key scheme-theoretic ideal calculation, not an adapter.
* `omegaBaseChangeComparison_surjective` uses that ideal equality and the
  existing cotangent-generation theorem to prove that the direct conormal
  comparison is surjective for every scalar extension.
* `omegaBaseChangeMap_isBaseChange_iff_comparison_injective` reduces the full
  conormal base-change statement exactly to injectivity of this explicit
  comparison. Thus the former Kähler/typeclass obstruction has been bypassed:
  the only remaining algebraic direction is a genuine kernel calculation.

Exact current production frontier: the augmented scalar extension, the
canonical conormal map, the generated-ideal equality, and surjectivity of
`S tensor_R omega(A) -> omega(A_S)` are complete. The immediate missing R3
theorem is injectivity of `omegaBaseChangeComparison`; after it is proved,
`omegaBaseChangeMap_isBaseChange_iff_comparison_injective` yields the complete
conormal base-change theorem. Its dual must then be matched with
`lieTangentBaseChangeRestrict` on affine identity charts. Independently, the
production Messing branch still needs fpqc descent of smoothness for the
vector-group torsor projection and Messing's Ext/base-change theorem for the
universal vector extension.

Failed approaches worth remembering: do not return to the three failed
Kähler-equivalence composites with simultaneous left/right tensor algebra
structures. The direct `Ideal.Cotangent` representation succeeded and should
remain the public comparison. A first attempt to express the augmentation
ideal equality by rewriting failed because the custom restricted-scalar
`AlgHom` and TensorProduct's native `includeRight` were not definitionally the
same as algebra maps; an explicit calculation through
`Algebra.TensorProduct.rid` resolved this cleanly. Preserve that calculation
instead of trying to force the algebra instances to unify by rewriting.

Exact next mathematical action: construct an explicit inverse to
`omegaBaseChangeComparison`. Base-change `universalAugDerivation A` to an
`S`-linear map `S tensor_R A -> S tensor_R omega(A)`, prove its augmented
Leibniz rule on tensor generators and then globally by tensor induction, and
use `omegaLift (A.baseChange S)` to factor it through `I_S/I_S^2`. Prove that
factor is a left inverse on the generators `1 tensor [x]`; this gives the
remaining injectivity and hence `IsBaseChange S (omegaBaseChangeMap A S)`.
This branch remains globally highest leverage among encoded internal
mathematics; rescan again after the injectivity/base-change theorem closes.

Verification passed for `RequestProject.Crystalline.LieAlgebraAffine` and the
downstream production builds
`RequestProject.Crystalline.LieTangentAffineComparison`,
`RequestProject.Vasiu.ActualHodgeMethodI`, and
`RequestProject.Vasiu.TargetMSpine` (8113 jobs). `git diff --check` passed.
Target M is not complete, no indispensable human input is required, and
neither completion marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: conormal base change proved; Lie base change for smooth pointed affine schemes over a PID complete)

This is the newest authoritative checkpoint. The preceding cycle had reduced
the R3 conormal base-change theorem to exactly one algebraic statement:
injectivity of `omegaBaseChangeComparison`. That statement is now proved, and
the whole affine Lie base-change theorem it was blocking is complete.

Target mathematical claim: for an augmented `R`-algebra `A` (a pointed affine
`R`-scheme) and any scalar extension `R -> S`, the canonical conormal map
`omega(A) -> omega(A_S)` exhibits `omega(A_S)` as `S tensor_R omega(A)`; and
consequently, for smooth `A` over a PID, `Lie(A_S) = S tensor_R Lie(A)`.
Source mathematics: Messing LNM 264 Ch. I (`Lie(G) = (e^* Omega^1)^dual`), the
conormal/right-exactness calculation for the split surjection `A -> R`, and
finite-free dual base change.

Mathematical progress in
`RequestProject/Crystalline/LieAlgebraAffine.lean`, new section
`BaseChangeConormal`:

* `baseChangeAugDerivation` is the scalar extension of the universal augmented
  derivation, `S tensor_R A -> S tensor_R omega(A)`,
  `s tensor a |-> s tensor [a - eps(a)]`, obtained as `LinearMap.baseChange`.
* `baseChangeAugDerivation_mul` proves the Leibniz rule over the NEW base:
  `d(zw) = eps_S(z) . d w + eps_S(w) . d z`, by double tensor induction. The
  tensor-generator case reduces to `universalAugDerivation_mul` plus scalar
  bookkeeping in `S`.
* `baseChangeAugDerivation_mul_eq_zero` derives that `d` kills `I_S^2`.
* `omegaBaseChangeRetraction` factors `d` through `omega(A_S)` using
  `omegaLift`, giving an actual `S`-linear map `omega(A_S) -> S tensor_R omega(A)`.
* `omegaBaseChangeRetraction_comparison` proves it is a left inverse of
  `omegaBaseChangeComparison`, hence
  `omegaBaseChangeComparison_injective`.
* `omegaBaseChangeMap_isBaseChange` is therefore the complete, unconditional
  conormal base-change theorem (no smoothness, finiteness, or flatness
  hypothesis), with `omegaBaseChangeEquiv` the resulting `S`-linear
  equivalence `S tensor_R omega(A) = omega(A_S)`.
* `lieAlgBaseChangeMap` composes the dualization theorem
  `lieAlgBaseChangeToDualTensor` with the dual of that equivalence to give the
  canonical geometric comparison `Lie(A) -> Lie(A_S)`, characterized by
  `lieAlgBaseChangeMap f (omegaBaseChangeMap x) = algebraMap R S (f x)`.
* `lieAlgBaseChangeMap_isBaseChange` proves it is a base change whenever
  `omega(A)` is finite free, and
  `lieAlgBaseChangeMap_isBaseChange_of_smooth_pid` removes even that
  hypothesis for smooth algebras over a PID.

Exact current production frontier: the affine half of Messing Lie base change
is finished. The remaining R3 work is (a) matching `lieAlgBaseChangeMap` with
the intrinsic `lieTangentBaseChangeRestrict` on affine identity charts, and,
independently, (b) fpqc descent of smoothness for the Messing vector-group
torsor projection, and (c) Messing's Ext/base-change theorem for the universal
vector extension.

Failed approaches worth remembering: do not return to the Kaehler-equivalence
composites (three variants previously deadlocked Lean elaboration on
simultaneous left/right tensor algebra structures). The successful route is
entirely inside `Ideal.Cotangent`: build the retraction from the base-changed
universal derivation and prove the Leibniz rule over the new base. In the
tensor-generator case, do not try to close the scalar bookkeeping with a bare
`congr`/`ring`; rewrite the `S`-coefficients into `smul` form first
(`smul_eq_mul` then `TensorProduct.smul_tmul'`).

Exact next mathematical action: perform a global R1--R7 rescan. If R3 remains
strongest, prove the compatibility of `lieAlgBaseChangeMap` with
`lieTangentBaseChangeRestrict` through `AffineIdentityChart`, which then
upgrades `exists_messingIdentityChart_lieDual_baseChange` from the dualization
half to full geometric Lie base change on the production Messing carrier.

Verification passed: `lake env lean` on
`RequestProject/Crystalline/LieAlgebraAffine.lean` and
`lake build RequestProject.Crystalline.LieTangentAffineComparison
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.TargetMSpine`
(8113 jobs). `#print axioms` on `omegaBaseChangeMap_isBaseChange` and
`lieAlgBaseChangeMap_isBaseChange_of_smooth_pid` reports only
`propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-23, newest authoritative: geometric chart base change proved; affine identity charts identified with scalar extensions)

This is the newest authoritative checkpoint. The preceding cycle completed the
algebraic conormal/Lie base-change theorems. This cycle supplied the missing
geometric half on affine identity charts and connected it to the production R3
carrier.

Target mathematical claim: for a group scheme `G` over `Spec R`, an affine
identity chart `U` of `G`, and a ring map `phi : R -> R'`, the preimage `U'` of
`U` in `G_{R'}` is again an affine identity chart, and its augmented coordinate
algebra is canonically the scalar extension of that of `U`. Source: Messing
LNM 264 Ch. I; Vasiu Va3 SS5.2.2/SS5.3.

Mathematical progress:

* `RequestProject/Crystalline/LieAlgebraAffine.lean` gained
  `AugmentedAlgebra.Equiv` (isomorphism of augmented algebras, with
  `omegaEquiv`), and the transported statements
  `omegaBaseChangeEquivOf`, `lieAlgBaseChangeEquivOf`, and
  `lieAlgBaseChangeEquivOf_of_smooth_pid`. These are the form in which the
  algebraic base-change theorems are consumed geometrically: the geometric
  scalar extension is only isomorphic to `S tensor_R A`, never equal to it.
* New file `RequestProject/Crystalline/LieChartBaseChange.lean`:
  - `bcProj`, `bcOpens` define the base-changed chart as the preimage of `U`
    under the projection `G_{R'} -> G`.
  - `baseChange_one_bcProj` proves the identity sections commute with the
    projection; `bcOpens_one` deduces that the base-changed chart still
    contains the whole base-changed identity section; `bcOpens_isAffineOpen`
    proves affineness (the projection is an affine morphism, being a base
    change of `Spec phi`).
  - `isPullback_bcOpens` is the cartesian square, obtained by pasting the
    restriction square of `U` along the projection with the base-change square
    of `G`.
  - `isPushout_bcChart` converts it into a pushout of coordinate rings: all
    four corners are affine, so `Scheme.isoSpec` naturality puts the square in
    `Spec.map` form and `Spec` being fully faithful reflects it.
  - `isPushout_coordAlgebra` rewrites that square over `R` and `R'` themselves.
  - `identityLift_bcOpens` and `aug_bcChartMap` prove the marked points match.
  - `bcCoordIso`, `bcCoordIso_tmul_one`, `bcCoordIso_one_tmul`,
    `aug_bcCoordIso`, and `bcCoordAugEquiv` assemble the isomorphism of
    augmented `R'`-algebras
    `(coordAug U) tensor_R R' = coordAug U'`.
  - `bcOmegaEquiv` and `bcLieEquiv` are the resulting conormal and Lie
    base-change isomorphisms on charts; the conormal one needs no hypothesis at
    all, the Lie one needs smoothness over a PID.
* `RequestProject/Vasiu/ActualHodgeMethodI.lean` gained
  `exists_messingIdentityChart_geometric_lie_baseChange`, which states this on
  the actual Messing total space after the torsor smoothness descent.

Exact current production frontier: chart-level Lie base change is complete in
both its algebraic and geometric halves. The remaining step for
`Va3.Lie.LieTangentIsBaseChangeStatement` is the naturality comparison: show
that `AffineIdentityChart.toLieAlg` intertwines `lieTangentBaseChange` with
`bcLieEquiv`. Because `omega` of the base-changed chart is generated over `R'`
by the image of `omega(U)`, it suffices to check the two functionals agree on
`omegaBaseChangeMap` of a class, which reduces to naturality of
`tangentPullback` under `dnumMap`/`bcPt`. Note that
`AffineIdentityChart.linearEquiv` requires `[IsLocalRing R]`, so the resulting
theorem will need `[IsLocalRing R']` as well; that is satisfied by the Vasiu
bases `R_e`, `V_0`, `V`. Independently, production still needs fpqc descent of
smoothness for the Messing torsor projection (checked: Mathlib has the
`DescendsAlong` machinery but no `RingHom.Smooth` codescent instance, so this
remains a genuine external boundary) and Messing's Ext/base-change theorem for
the universal vector extension (the `hE` input of
`dMessingAbelianUVE_baseChange`).

Failed approaches worth remembering: do not use `attribute [local instance]
coordAlgebra` and then `rw` with `AlgHom.commutes` on an
`AugmentedAlgebra.aug`; the structure field instance and the locally-installed
`coordAlgebra` instance are definitionally but not syntactically equal, and the
rewrite fails. Discharge such goals with an explicitly typed `have` instead.
Likewise, phrase tensor inductions over `Gamma(U, top)` rather than over
`(coordAug U hUone).carrier`, or the multiplication instance fails to
synthesize.

Exact next mathematical action: perform a global R1--R7 rescan. If R3 remains
strongest, prove
`AffineIdentityChart.toLieAlg (lieTangentBaseChange phi G v) = bcLieEquiv (1 tensor toLieAlg v)`
and conclude `LieTangentIsBaseChangeStatement` for smooth group schemes over a
local PID with local target.

Verification passed: `lake build RequestProject.Crystalline.LieChartBaseChange`,
`RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and `RequestProject.Vasiu.TargetMSpine`
(8115 jobs). `#print axioms` on `bcCoordAugEquiv` and `bcLieEquiv` reports only
`propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: LieTangentIsBaseChangeStatement PROVED and discharged on the production carrier)

This is the newest authoritative checkpoint. The previously isolated boundary
`Va3.Lie.LieTangentIsBaseChangeStatement` - recorded in the roadmap as "only
the theorem upgrading that map to an isomorphism remains external" - is now a
theorem, and the production `D_Messing` base change no longer takes it or
finite-freeness as named inputs.

Target mathematical claim: for a smooth group scheme `G` over a local
principal ideal domain `R` and a ring map `phi : R -> R'` with `R'` local, the
intrinsic comparison map exhibits `Lie(G_{R'})` as `R' tensor_R Lie(G)`. This
is Messing LNM 264 Ch. I.

Mathematical progress:

* `RequestProject/Crystalline/LieChartBaseChange.lean`:
  - `tangentLift_bcOpens` proves that the factored dual-number point of a
    base-changed tangent vector agrees with the base change of the factored
    point, by cancelling the open immersion and applying
    `bcPt_comp_map_fst`.
  - `tangentPullback_bcChartMap` is the resulting naturality of chart
    coordinate pullback: pulling back along the base-changed vector is
    `dnumMap phi` applied to the original pullback.
  - `bcOmegaEquiv_one_tmul_toCotangent` identifies the image of a conormal
    generator under the chart identification.
  - `toLieAlg_bcOpens` proves the compatibility square: the intrinsic
    base change of tangent vectors becomes `1 tensor -` under the chart
    identification. The proof reduces to conormal generators (both sides are
    `R'`-linear and the comparison is surjective) and there evaluates both to
    `phi(ell(x))`.
  - `lieTangentIsBaseChange_of_chart` and `lieTangentIsBaseChange` conclude
    `LieTangentIsBaseChangeStatement`, composing the chart identification at
    both bases with `bcLieEquiv` via `IsBaseChange.of_equiv`.
  - `lieTangent_free`, `lieTangent_free_finite` derive finite freeness of
    `LieTangent R G` over a local PID from chart finiteness and
    torsion-freeness, so that input is no longer supplied by hand either.
* `RequestProject/Crystalline/LieAlgebraAffine.lean` gained the evaluation
  formulas `omegaBaseChangeEquivOf_one_tmul`,
  `lieAlgBaseChangeEquivOf_one_tmul_apply`, and
  `lieAlgBaseChangeEquivOf_of_smooth_pid_one_tmul_apply`.
* `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean` gained
  `lieTangentIsBaseChange_universalVectorExtension` and
  `dMessingAbelianUVE_baseChange_of_smooth`, the latter needing only the
  universal-extension comparison `hE`.
* `RequestProject/Vasiu/ActualHodgeMethodI.lean` gained
  `messingLieTangent_isBaseChange` and
  `dMessing_baseChange_of_universalComparison` on the actual carrier.
* `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md` and the header of
  `LieTangentBaseChange.lean` were corrected: the theorem is no longer
  external.

Exact current production frontier: R3's `D_Messing` base change now has
exactly two remaining inputs, both genuinely external:

1. fpqc descent of smoothness for the Messing torsor projection
   `E -> A`. Mathlib has `MorphismProperty.DescendsAlong` and
   `HasRingHomProperty.descendsAlong` but no `RingHom.Smooth`
   `CodescendsAlong` instance, so faithfully flat descent of smoothness would
   have to be formalized. Everything downstream of it is already conditional
   on `Smooth proj.left` only.
2. Messing's Ext/base-change theorem for the universal vector extension, i.e.
   `UniversalVectorExtensionBaseChangeStatement` (`hE`).

Failed approaches worth remembering: nothing new failed this cycle; the plan
recorded in the previous checkpoint worked as written. Two Lean-level notes:
`omit [IsLocalRing R']` is needed on the chart lemmas that do not mention the
target base, or the section variable is auto-included and the argument order
of later applications changes; and `lieAlgBaseChangeEquivOf_of_smooth_pid`
needs its own evaluation lemma because the `Module.Free`/`Module.Finite`
instances it installs by `letI` are not the ones instance search finds.

Exact next mathematical action: perform a global R1--R7 rescan. R3's remaining
two inputs are external in the precise sense above, so the next cycle should
compare them against R1 (actual Shimura/Siegel carrier construction cone), R2A
(the single source-specific comparison isomorphism between the AE.3 descended
group over Z_(p) and the Hodge-carried integral model), R4, and R5. If R3 is
still chosen, the cheapest of the two is fpqc descent of smoothness, which is a
self-contained commutative-algebra formalization (faithfully flat descent of
`RingHom.Smooth`) that Mathlib's descent framework would then lift to schemes
automatically.

Verification passed: `lake build` of
`RequestProject.Crystalline.LieChartBaseChange`,
`RequestProject.Crystalline.AbelianUniversalVectorExtension`,
`RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and
`RequestProject.Vasiu.TargetMSpine` (8115 jobs). `#print axioms` on
`Va3.Lie.AffineIdentityChart.lieTangentIsBaseChange`,
`messingLieTangent_isBaseChange`, and
`dMessing_baseChange_of_universalComparison` reports only
`propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: global rescan performed; flat base change of a presentation's kernel proved)

This is the newest authoritative checkpoint. A full rescan of the proof
database was performed against the authoritative ledger
`docs/reports/TARGET_M_RESIDUAL_BOUNDARY_CENSUS.md` rather than against the
R1--R7 prose, and the result changes the standing priority order.

Rescan findings:

* The repository is `sorry`-free and declares no custom `axiom`; all 52
  textual occurrences of "sorry" are docstring claims of its absence.
* `TargetMSpine.targetMSpine` is *proved* from one narrow external input,
  `Va3Lemma623TransferTheorem`, plus the boundary classes. The census lists
  eight residual boundaries.
* Seven of the eight are deliberately imported source theorems or classes
  (Deligne axioms, good embedding, Weil-restriction construction, pro-etale
  cover class, scheme normalization, integral canonical model, Va3 Lemma
  6.2.3). Roadmap goal 3 explicitly permits these as narrowly stated
  source-indexed imports.
* Exactly one residual item is standard mathematics that the project is
  obliged to prove rather than import: **faithfully flat descent of
  smoothness**, needed to discharge `Smooth proj.left` for the Messing torsor
  projection. It gates every production R3 theorem, including all of the
  previous cycle's work, so discharging it converts a large body of already
  proved conditional mathematics into unconditional theorems. It is therefore
  the global highest-leverage edge.
* Checked and rejected as shortcuts: the Messing torsor has no Zariski
  trivialization and no section (`isIso_underlyingCompare` trivializes only
  after pullback along `proj` itself); Mathlib has no fibrewise smoothness
  criterion (`Smooth <-> flat + lfp + smooth fibres`) and no `RingHom.Smooth`
  `CodescendsAlong` instance.

Feasibility established this cycle:

* Mathlib already has `RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`
  (`Mathlib/RingTheory/Finiteness/Descent.lean`), the scheme-level bridge
  `HasRingHomProperty.descendsAlong`, and `KaehlerDifferential.tensorKaehlerEquiv`.
* The missing inner piece is flat base change for `H^1(L)`. Mathlib's
  `Algebra.Extension.tensorH1Cotangent` needs the map of presentations to be
  formally etale, which covers localizations but not a general flat base
  change, and it is stated for two extensions of the *same* base ring.

Mathematical progress in the new file
`RequestProject/Foundations/ExtensionFlatBaseChange.lean`:

* `bcHom` is the canonical map of extensions from `P : Extension R S` to
  `P.baseChange : Extension T (T tensor_R S)`.
* `rightAlgebra_smul_tmul` and `commRight` supply the right-factor scalar
  calculus, giving the instance that `T tensor_R P.Ring` is flat over `P.Ring`
  whenever `T` is flat over `R`.
* `bcKerMap` is the canonical comparison
  `P.baseChange.Ring tensor_{P.Ring} P.ker -> P.baseChange.ker`.
* `bcKerMap_injective` is proved by factoring the comparison through
  `P.baseChange.Ring tensor_{P.Ring} P.Ring` and applying flatness of
  `P.baseChange.Ring` over `P.Ring` to the inclusion `P.ker -> P.Ring`. This
  avoids the four-step associativity/commutativity chain that the obvious
  route requires.
* `bcKerMap_surjective` is proved from flat exactness of
  `P.ker -> P.Ring -> S` tensored with `T`, together with an explicit
  preimage on tensor generators.

So `J = (T tensor_R P.Ring) tensor_{P.Ring} I` holds, which is exactly
hypothesis `H_2` of `Algebra.Extension.tensorCotangent`.

Failed approaches worth remembering: `Module.Flat.of_linearEquiv` needs a
`P.Ring`-linear commutation of the two tensor factors, which
`TensorProduct.comm` does not provide; `commRight` supplies it, and its
`map_smul'` must be proved through `Algebra.smul_def` and
`Algebra.TensorProduct.tmul_mul_tmul`, not by `show` against a presumed defeq.
Do not try to apply `Extension.tensorCotangent` directly: it is stated for
`P : Extension R S` and `Q : Extension R T` over a common base, whereas the
base-changed presentation lives over `T`.

Exact next mathematical action: prove the change-of-base analogue of
`Extension.tensorCotangent`, reusing `bcKerMap_injective`/`bcKerMap_surjective`
and the `tensorCotangentInvFun` strategy, to obtain
`(T tensor_R S) tensor_S P.Cotangent = P.baseChange.Cotangent`. Then the
cotangent-space comparison, which for a flat base change follows from
`KaehlerDifferential.tensorKaehlerEquiv` on polynomial rings instead of from
formal etaleness; then `H^1(L)`; then `Algebra.Smooth` descent assembled with
the Mathlib finite-presentation codescent; then
`RingHom.Smooth.CodescendsAlong`; then the scheme bridge; then `hproj` for the
Messing torsor. Each stage is a separate committable edge.

Verification passed: `lake build
RequestProject.Foundations.ExtensionFlatBaseChange` (1917 jobs), no warnings.
`#print axioms` on `bcKerMap_injective` and `bcKerMap_surjective` reports only
`propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: cotangent module proved to commute with flat base change; root report tree deduplicated)

This is the newest authoritative checkpoint. It records stage 2 of the
faithfully-flat-descent-of-smoothness edge identified by the previous rescan,
together with a repository hygiene pass.

Mathematical progress in
`RequestProject/Foundations/ExtensionFlatBaseChange.lean`:

* `bcOverBase` rereads the base-changed presentation `P.baseChange`, which is
  an extension of `T`, as an extension of the original base ring `R`. Same
  ring, same kernel, same cotangent module; only the `algebra_1` field and the
  scalar tower change. This is what makes Mathlib's
  `Algebra.Extension.tensorCotangent` applicable, since that theorem is stated
  for two extensions of a common base ring.
* `bcHomR`, `bcOverBaseRingAlgebra`, `bcHomR_halg` transport the canonical hom
  and the required algebra instance to the reread extension.
* `bcKerMapR_bijective` is `bcKerMap_injective` and `bcKerMap_surjective` from
  the previous cycle, accepted definitionally at the reread extension.
* `bcCotangentEquiv` is the payoff: **the cotangent module of a presentation
  commutes with flat base change**,
  `I_S / I_S^2 = (T tensor_R S) tensor_S (I / I^2)`.

Repository hygiene:

* 162 root-level `.md` files were byte-identical to their `docs/reports/`
  copies and 13 more were stale older snapshots superseded in `docs/reports/`
  or `docs/`; all were deleted, so `docs/reports/` is now the single canonical
  copy. A stale prompt-draft download artifact was deleted too. Root went from
  193 markdown files to 18, and the tracked file count from 1252 to 1078.
* `README.md` gained a pointer saying where the reports live, since it names
  many of them in prose (it contains no markdown links, so nothing broke).
* `docs/reports/NONAFFINE_LIE_MESSING_REPAIR_REPORT.md` listed
  `LieTangentIsBaseChangeStatement` among its unproved statements; it now
  records that the statement is proved.
* `TASK_STATE.md` gained a "Current state" digest at the top. The file remains
  append-only and the last checkpoint remains authoritative; the digest exists
  because the live frontier was otherwise invisible without scrolling 5800
  lines.

Exact current production frontier: unchanged in kind. The descent chain now
has stages 1 and 2 proved. Stage 3 is the cotangent-*space* comparison
`(T tensor_R S) tensor_S P.CotangentSpace = P.baseChange.CotangentSpace`. For a
flat base change this should follow from
`KaehlerDifferential.tensorKaehlerEquiv` applied to the polynomial rings,
rather than from the formal etaleness that Mathlib's
`Extension.tensorCotangentSpace` assumes. Stage 4 combines stages 2 and 3 with
flatness of `S -> T tensor_R S` to get `H^1(L)`; stage 5 assembles
`Algebra.Smooth` descent with
`RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`; stage 6 is
`RingHom.Smooth.CodescendsAlong` and the scheme bridge
`HasRingHomProperty.descendsAlong`; stage 7 applies it to the Messing torsor
projection to discharge `hproj`.

Failed approaches worth remembering: do not try to make instance search find
`Algebra P.Ring (bcOverBase P).Ring` on its own — the type is only
definitionally `T tensor_R P.Ring`, so the instance must be supplied by an
`inferInstanceAs` def installed as a local instance, exactly as for
`bcRingAlgebra`. Also, place every lemma that mentions `T` inside the
`Module.Flat R T` section or Lean will report the section variable as
uninstantiable rather than unused.

Verification passed: `lake build
RequestProject.Foundations.ExtensionFlatBaseChange` (1917 jobs), no warnings,
and `lake build RequestProject.Vasiu.TargetMSpine` (8066 jobs) after the file
deletions. `#print axioms VasiuICM.FlatBaseChange.bcCotangentEquiv` reports
only `propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: cotangent space proved to commute with base change; Extension instance shadowing diagnosed)

This is the newest authoritative checkpoint. It records stage 3 of the
faithfully-flat-descent-of-smoothness edge.

Mathematical progress in
`RequestProject/Foundations/ExtensionFlatBaseChange.lean`:

* `bcTargetAlgebra`, `bcRingTargetAlgebra`, `bcTargetTower`,
  `bcRingTargetTower`, `bcRingTower` supply the scalar actions and towers
  relating `P.Ring`, `S`, `T tensor_R P.Ring` and `T tensor_R S`.
* `bcCotangentSpaceEquiv` proves **the cotangent space of a presentation
  commutes with base change**:
  `(T tensor_R S) tensor_S P.CotangentSpace = (T tensor_R S) tensor_{T tensor_R P.Ring} Omega[(T tensor_R P.Ring)/T]`.
  This needs *no* flatness at all: it is Kahler base change for the polynomial
  ring (`KaehlerDifferential.tensorKaehlerEquiv`, whose `Algebra.IsPushout`
  hypothesis is automatic for a tensor product) composed with two
  `AlgebraTensorModule.cancelBaseChange` steps.
* `bcCotangentSpace_eq` records that the target is definitionally the cotangent
  space of the base-changed presentation.

Failed approaches worth remembering (important, cost most of this cycle):
`Algebra.Extension` declares a generic instance
`Algebra R_0 P.Ring := Algebra.compHom P.Ring (algebraMap R_0 R)` for every
`R_0` acting compatibly. On `(P.baseChange).Ring` this **displaces** the native
`TensorProduct.leftAlgebra`, so `Algebra T (P.baseChange).Ring` and
`Algebra T (T tensor_R P.Ring)` are definitionally but not syntactically the
same. Consequences observed:

* `inferInstanceAs` transport of `IsScalarTower R P.Ring (T tensor_R P.Ring)`
  and of `Algebra.IsPushout R T P.Ring (T tensor_R P.Ring)` to the
  `(P.baseChange).Ring` phrasing fails with a type mismatch naming
  `P.baseChange.instRingOfIsScalarTower`.
* Stating the cotangent-space equivalence with `(P.baseChange).CotangentSpace`
  as its target makes `whnf` diverge (it exhausted 2,000,000 heartbeats in 70
  seconds), even though the bare *type* equality is provable by `rfl` in eight
  seconds.

The rule to follow: phrase everything about the base-changed presentation with
the explicit `T tensor_R P.Ring`, and cross over to the bundled
`(P.baseChange)` only through a `rfl` lemma at the level of types, never by
unifying a bundled `LinearEquiv`.

Exact current production frontier: stages 1--3 of the descent are proved (the
kernel, the cotangent module, and the cotangent space). Stage 4 is flat base
change for `H^1(L)`: `H^1` is the kernel of `cotangentComplex`, and with
stages 2 and 3 identifying source and target, flatness of `S -> T tensor_R S`
makes the kernel commute with the tensor product. The endgame after that is
short, because `Algebra.FormallySmooth` is *defined* in Mathlib as
`Projective A Omega[A/R]` plus `Subsingleton (H1Cotangent R A)`: `Subsingleton`
descends by faithful flatness, `Projective` descends because `Omega` is
finitely presented and projective equals flat for such modules, and
`FinitePresentation` descends by
`RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`. Then
`RingHom.Smooth.CodescendsAlong`, then `HasRingHomProperty.descendsAlong`, then
`Smooth proj.left` for the Messing torsor.

Verification passed: `lake build
RequestProject.Foundations.ExtensionFlatBaseChange` (1918 jobs), no warnings.
`#print axioms VasiuICM.FlatBaseChange.bcCotangentSpaceEquiv` reports only
`propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: stage 4 blocked on Extension bundling, two routes identified)

This is the newest authoritative checkpoint. Stages 1--3 of the
faithfully-flat-descent-of-smoothness edge are proved and committed. Stage 4
(flat base change for `H^1(L)`) was attempted and is blocked on a Lean
engineering obstacle that is now precisely reproduced; two routes around it are
identified. No mathematics is in doubt.

The obstacle. `Extension.H1Cotangent` is the kernel of `cotangentComplex`,
whose source and target are the *bundled* `P.Cotangent` and
`P.CotangentSpace`. Stage 2 (`bcCotangentEquiv`) is already in bundled form,
but stage 3 (`bcCotangentSpaceEquiv`) is not: any attempt to state it with
`(P.baseChange).CotangentSpace` as its target makes `whnf` diverge. Measured:

* `example : (P.baseChange).CotangentSpace = (T tensor_R S) tensor_{T tensor_R P.Ring} Omega[(T tensor_R P.Ring)/T] := rfl`
  succeeds in 8 seconds -- so the *types* are definitionally equal and the
  check is cheap;
* `noncomputable def _ : ... ≃ₗ[T tensor_R S] (P.baseChange).CotangentSpace := bcCotangentSpaceEquiv P`
  exhausts 2,000,000 heartbeats in 70 seconds -- so unifying the bundled
  `LinearEquiv` is what diverges, not the type equality.

Tried and rejected: forcing the native tensor algebra onto
`(P.baseChange).Ring` with `attribute [local instance 5000]` on an
`inferInstanceAs` definition. This does not help (still times out at 800,000
heartbeats), so the divergence is not only the `Algebra T (P.baseChange).Ring`
instance that `Algebra.Extension`'s generic
`Algebra R_0 P.Ring := Algebra.compHom ...` displaces; the `algebra_2` field,
which `Extension.baseChange` obtains through `Extension.ofSurjective`, is also
involved.

Route A (preferred). Stop using `Extension.baseChange`. Define the
base-changed presentation directly with fully explicit fields -- `Ring` the
literal `T tensor_R P.Ring`, `algebra_2` the literal
`(Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R P.Ring S)).toAlgebra`,
`sigma` reused from the existing object since it plays no part in the cotangent
modules. Then `Q.Ring`, `Q.algebra_2` and `Q.CotangentSpace` all elaborate to
the native tensor instances and stage 3 lands in bundled form directly. Stages
1 and 2 must be reproved against the new object, but their proofs
(`bcKerMap_injective`, `bcKerMap_surjective`, and the `bcOverBase` reread) are
short and should transfer with only the object renamed.

Route B. Avoid the bundled `Extension` API for `H^1` as well: define the
comparison as the kernel of the explicit cotangent complex, prove it is a base
change from stages 2 and 3 plus flatness of `S -> T tensor_R S`, and connect to
`Algebra.H1Cotangent` only at the very end, using that `Algebra.H1Cotangent` is
independent of the chosen presentation (both presentations here are by
polynomial rings, hence formally smooth, which is the hypothesis of Mathlib's
`Extension.H1Cotangent.equivOfFormallySmooth`).

Route A is preferred because it keeps Mathlib's `tensorCotangent` reusable;
Route B is the fallback if the explicit presentation still triggers the same
divergence.

**Route A was tried and also diverges** (2026-08-24, same cycle). A presentation
built with explicit fields -- `Ring := T tensor_R P.Ring`, `algebra_2` the
literal `(Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R P.Ring S)).toAlgebra`,
`sigma` from surjectivity -- still makes the elaborator exhaust 1,000,000
heartbeats, now failing in `isDefEq` rather than `whnf`, when the
cotangent-space chain is stated against its `CotangentSpace`. Making the local
`Algebra (T tensor_R P.Ring) (T tensor_R S)` instance the *same literal term*
as the presentation's `algebra_2` did not help either. The conclusion is that
the cost is not the algebra instances alone: `Extension.CotangentSpace` is a
tensor product over `KaehlerDifferential`, itself a quotient of a free module
on the whole ring, and any defeq check that is not syntactically immediate on
that object is expensive.

**Route C (now preferred).** Do what Mathlib itself does in
`Extension.tensorCotangentSpace`: never state a cross-type equivalence at all.
Define the comparison as `((CotangentSpace.map f).liftBaseChange S')`, which is
bundled at both ends so no unification across phrasings is ever required, and
prove it bijective by an element-level argument using
`KaehlerDifferential.tensorKaehlerEquiv`. Mathlib's proof of
`tensorCotangentSpace` is the template; the only change is that its
`FormallyEtale` hypothesis is replaced by the pushout instance
`Algebra.IsPushout R T P.Ring (T tensor_R P.Ring)`, which holds automatically
for a tensor product. The already-proved `bcCotangentSpaceEquiv` stays as the
explicit-form statement of the same fact and can be used inside the bijectivity
proof if it is needed pointwise.

**Route C was started and its key step verified** (2026-08-24, same cycle).
With a presentation `bcExt` built from explicit fields, the bundled comparison

```
bcCSMap : (T tensor_R S) tensor_S P.CotangentSpace ->L[T tensor_R S] (bcExt P).CotangentSpace
        := (Extension.CotangentSpace.map (bcHomT P)).liftBaseChange (T tensor_R S)
```

**elaborates in under eight seconds** -- no divergence at all. This confirms
the diagnosis: the blowup was never the mathematics or the algebra instances
individually, it was stating an equivalence whose two sides are phrased
differently. `Extension.CotangentSpace.map` supports presentations over
*different* base rings (`{R S} P` and `{R' S'} P'` with
`[Algebra R R'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S']`), which
is exactly the configuration needed here, so nothing has to be reread.

What remains for Route C is bijectivity, transcribing Mathlib's
`Extension.tensorCotangentSpace` proof with
`KaehlerDifferential.tensorKaehlerEquiv` in place of
`tensorKaehlerEquivOfFormallyEtale`. The needed generator lemma already exists:
`KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul R T P.Ring 1 a` gives
`(tensorKaehlerEquiv ...).symm (D T _ (1 tensor a)) = 1 tensor D R P.Ring a`,
which is the analogue of the
`tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap` step in Mathlib's proof.

The first transcription attempt failed on **instance hygiene**, not on the
mathematics: with the ambient `attribute [local instance]
Algebra.TensorProduct.rightAlgebra` in scope, adding Mathlib's
`letI := f.toRingHom.toAlgebra` creates two competing
`Algebra P.Ring (T tensor_R P.Ring)` instances, and typeclass search then
exhausts its 20000-heartbeat budget on
`Module (T tensor_R P.Ring) Omega[T tensor_R P.Ring / T]` and on
`LinearMap.CompatibleSMul`. The fix is to give the bijectivity proof its own
section with exactly one such instance in scope -- Mathlib's
`f.toRingHom.toAlgebra` -- and no ambient `rightAlgebra`.

Exact next mathematical action: implement Route A, then stage 4, then the
endgame recorded in the previous checkpoint (`Subsingleton` and `Projective`
descend by faithful flatness, `FinitePresentation` by Mathlib's codescent,
giving `RingHom.Smooth.CodescendsAlong` and then `Smooth proj.left` for the
Messing torsor).

Verification: no new declarations this cycle beyond those already committed;
the file continues to build (1918 jobs) with no warnings. Target M is not
complete, no indispensable human input is required, and neither marker was
created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Route C map verified, bijectivity blocked; full attempt log)

This is the newest authoritative checkpoint. It closes the cycle on descent
stage 4 with a complete record of what was tried, so the next cycle does not
repeat any of it.

What is proved and committed: stages 1--3 of faithfully flat descent of
smoothness --- `bcKerMap_injective`, `bcKerMap_surjective` (the kernel of a
presentation commutes with flat base change), `bcCotangentEquiv` (the cotangent
module does), `bcCotangentSpaceEquiv` (the cotangent space does, in explicit
phrasing, needing no flatness).

What is verified but not committed: with a presentation `bcExt` built from
explicit fields, the *bundled* comparison

```
(Extension.CotangentSpace.map (bcHomT P)).liftBaseChange (T tensor_R S)
  : (T tensor_R S) tensor_S P.CotangentSpace ->L (bcExt P).CotangentSpace
```

elaborates in eight seconds. `Extension.CotangentSpace.map` supports
presentations over different base rings, so this is the right shape and no
rereading is needed.

What is blocked: upgrading that map to a `LinearEquiv` by supplying `invFun`
and the two inverse proofs, transcribing Mathlib's
`Extension.tensorCotangentSpace` with `KaehlerDifferential.tensorKaehlerEquiv`
in place of `tensorKaehlerEquivOfFormallyEtale`.

Complete list of attempts, all of which diverge (do not repeat):

1. Target `(P.baseChange).CotangentSpace`, body the explicit chain --- `whnf`
   timeout at 2,000,000 heartbeats (70 s), although the bare type equality is
   `rfl` in 8 s.
2. As (1) with `attribute [local instance 5000]` forcing the native tensor
   algebra on `(P.baseChange).Ring` --- still times out at 800,000.
3. Presentation `bcExt` with explicit fields instead of `Extension.baseChange`
   --- moves the failure from `whnf` to `isDefEq`, still 1,000,000 heartbeats.
4. As (3) with the local `Algebra (T tensor_R P.Ring) (T tensor_R S)` instance
   made the *same literal term* as `bcExt.algebra_2` --- no improvement.
5. Marking `bcExt` `@[reducible]` --- reintroduces typeclass explosion
   (`synthInstance` exhausts its 20,000 budget on
   `Module (T tensor_R P.Ring) Omega[T tensor_R P.Ring / T]`).
6. Supplying the pushout instance for both phrasings simultaneously, and
   separately using a single phrasing `(bcExt P).Ring` everywhere inside the
   definition --- both exceed 500 s and were killed.

The one configuration that got close is: no ambient
`Algebra.TensorProduct.rightAlgebra` (install it only for the base, as
`Algebra S (T tensor_R S)`), `bcExt` not reducible, Mathlib's own `letI`
sequence inside the definition. That version elaborates the whole definition in
nine seconds and leaves exactly **two** unsolved goals, both caused by the same
syntactic mismatch: the goal mentions `(bcExt P).Ring` where the auxiliary
facts mention `T tensor_R P.Ring`. Every attempt to close that mismatch is what
reintroduces divergence.

Note on method: one intermediate run appeared to succeed but did not --- the
exit status was read after a pipe into `head`, so it reported `head`'s status,
not Lean's. Check Lean's own exit status, or check for the absence of a timeout
message, before recording a success.

Exact next mathematical action: profile, do not guess. Run the nine-second
variant under `set_option trace.profiler true` and `count_heartbeats in` to
identify which subterm of the two remaining goals is expensive. A promising
structural fix, untried: introduce `abbrev bcRing (P) := T tensor_R P.Ring`
*before* `bcExt`, define `bcExt.Ring := bcRing P`, and write `bcRing P`
everywhere, so the two phrasings share a head symbol and unification never has
to unfold a structure projection against a tensor product. If profiling shows
the cost is inside `KaehlerDifferential` rather than in the instances, the
fallback is Route B: define `H^1` as the kernel of the explicit cotangent
complex, prove it is a base change from stages 2 and 3 plus flatness, and
connect to `Algebra.H1Cotangent` only at the end through presentation
independence.

Verification: no new committed declarations this cycle; the committed file
continues to build (1918 jobs) with no warnings. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: the stage-4 blocker is broken; bundled cotangent-space equivalence proved)

This is the newest authoritative checkpoint. The elaboration wall recorded in
the previous three checkpoints is **resolved**. The new file
`RequestProject/Foundations/ExtensionCotangentBaseChange.lean` proves

```
bcExtCotangentSpaceEquiv :
  (T tensor_R S) tensor_S P.CotangentSpace  =L[T tensor_R S]  (bcExt P).CotangentSpace
```

as an actual `LinearEquiv` onto the cotangent space of an actual
`Algebra.Extension`, which is the form flat base change for `H^1(L)` needs.

What the resolution was. Three independent things were required, and the
previous cycles had at most two of them at a time:

1. `bcExt`, the base-changed presentation, is built with **explicit fields**
   instead of `Extension.baseChange`, so `algebra_1` is the native
   tensor-product algebra rather than one reached through
   `Extension.ofSurjective`.
2. `Algebra.TensorProduct.rightAlgebra` is **not** enabled for all pairs. Only
   `Algebra S (T tensor_R S)` is installed, as `bcBaseRightAlgebra`. Enabling
   the general instance puts a second `Algebra P.Ring (T tensor_R P.Ring)`
   next to the one Mathlib's proof introduces by `letI`, and typeclass search
   then diverges. This was the actual cause of the 20000-heartbeat
   `synthInstance` failures.
3. The comparison is defined as Mathlib's canonical
   `(Extension.CotangentSpace.map f).liftBaseChange`, never as an equivalence
   between two differently phrased types. `Extension.CotangentSpace.map`
   accepts presentations over *different* base rings, so no rereading is
   needed for this half.

Two tactic-level facts that cost most of the debugging and must be kept:

* In `left_inv` the auxiliary `tensorKaehlerEquiv` fact must be stated in the
  same **mixed** phrasing the goal uses --- `tensorKaehlerEquiv` at
  `T tensor_R P.Ring` but `D` at `(bcExt P).Ring` --- and applied with `erw`.
  The two sides print character for character identically and are accepted by
  `exact`, but `rw` and `simp` both refuse to match them, because the instance
  arguments differ invisibly.
* Normalising the goal with `dsimp only [bcExt]` is **not** a substitute: it
  delta-expands the instances, after which no rewrite matches at all. It is
  still needed in `right_inv`, whose goal is already in the explicit phrasing.

Correction to the previous checkpoint: it recorded the cost as intrinsic to
`KaehlerDifferential` defeq. That was wrong. The cost was competing algebra
instances plus equivalence-shaped statements; with those removed the whole
definition elaborates in about ten seconds.

Exact next mathematical action: stage 4. Transcribe Mathlib's
`Algebra.Extension.tensorH1Cotangent` for `bcExt`. Two inputs are needed:
`bcExtCotangentSpaceEquiv` (done, used only through `.injective`), and the
cotangent-module comparison `(T tensor_R S) tensor_S P.Cotangent = bcExt.Cotangent`.
The latter needs the kernel bijectivity of the previous cycles restated for
`bcHomT`, and then `Extension.tensorCotangent` applied through a reread of
`bcExt` over `R` (as `bcOverBase` already does for `P.baseChange`), since
`tensorCotangent` is stated for two extensions of a common base. After stage 4
the endgame is short and already written down: `Subsingleton` and `Projective`
descend by faithful flatness, `FinitePresentation` by
`RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`, giving
`RingHom.Smooth.CodescendsAlong` and then `Smooth proj.left` for the Messing
torsor.

Verification passed: `lake build
RequestProject.Foundations.ExtensionCotangentBaseChange` (1919 jobs), no
warnings, and Lean's own exit status checked directly rather than through a
pipe. `#print axioms VasiuICM.FlatBaseChange.bcExtCotangentSpaceEquiv` reports
only `propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: both H^1 inputs proved; only the tensorH1Cotangent transcription remains)

This is the newest authoritative checkpoint. Continuing from the resolution of
the elaboration wall, both inputs that flat base change for `H^1(L)` needs are
now proved in
`RequestProject/Foundations/ExtensionCotangentBaseChange.lean`.

Mathematical progress this cycle:

* `bcExtOverBase` rereads the explicit base-changed presentation `bcExt` over
  the original base ring `R`. Its `isScalarTower` field cannot be discharged by
  a tactic block inside the structure literal (the `Ring` and `algebra_2`
  fields are still metavariables there, and typeclass search gets stuck on
  `Algebra R ?m`); the tower equality is therefore proved first as the
  standalone `bcExtOverBase_algebraMap_eq` and passed as a term.
* `bcHomOB` is the canonical hom into it, `bcRingAlgebraOB` the algebra
  instance phrased at `(bcExtOverBase P).Ring`, and the flatness instance is
  re-derived there from `commRight`.
* `bcKerMapOB_injective` and `bcKerMapOB_surjective` restate the kernel
  bijectivity of the earlier cycles against this presentation.
* `bcExtCotangentEquiv` is the resulting cotangent-module comparison
  `(T tensor_R S) tensor_S P.Cotangent = (bcExtOverBase P).Cotangent`, via
  Mathlib's `Extension.tensorCotangent`.

So the two inputs of `Extension.tensorH1Cotangent` are both available:
`bcExtCotangentSpaceEquiv` (used only through `.injective`) and
`bcExtCotangentEquiv`.

One measured caveat for the next cycle. `bcExtCotangentEquiv` lands in
`(bcExtOverBase P).Cotangent` while `bcExtCotangentSpaceEquiv` lands in
`(bcExt P).CotangentSpace`. The two cotangent modules are the *same type* ---
`example : (bcExtOverBase P).Cotangent = (bcExt P).Cotangent := rfl` is
accepted --- but retyping the bundled equivalence across them exhausts 400000
heartbeats, exactly like every other cross-phrasing retyping here. The
now-established rule applies: **never retype a bundled `LinearEquiv` across
phrasings**. So the `H^1` construction must either be phrased against one
presentation throughout, or relate the two maps elementwise.

Method note that must not be lost: several lemmas in this file need
`omit [Module.Flat R T] in`, and the two structure-literal presentations must
keep their fields written as the explicit `T tensor_R P.Ring` and
`bcExtAlgebra P` rather than as projections of each other.

Exact next mathematical action: transcribe
`Algebra.Extension.tensorH1Cotangent` for this configuration, phrasing the
whole construction against `bcExtOverBase` if its `CotangentSpace` can be
reached, or otherwise against `bcExt` with the cotangent-module comparison
rebuilt there directly (as `(Extension.Cotangent.map (bcHomT P)).liftBaseChange`,
bundled, with bijectivity transcribed from `tensorCotangentInvFun`). After that
the endgame is unchanged and short: `Subsingleton` and `Projective` descend by
faithful flatness, `FinitePresentation` by
`RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`, giving
`RingHom.Smooth.CodescendsAlong`, the scheme bridge
`HasRingHomProperty.descendsAlong`, and finally `Smooth proj.left` for the
Messing torsor --- which discharges `hproj` and makes the whole R3 body proved
in the previous cycles unconditional.

Verification passed: `lake build
RequestProject.Foundations.ExtensionCotangentBaseChange` (1919 jobs), zero
warnings, Lean's exit status checked directly. `#print axioms` on
`bcExtCotangentSpaceEquiv` and `bcExtCotangentEquiv` reports only
`propext, Classical.choice, Quot.sound`. Target M is not complete, no
indispensable human input is required, and neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: algebraic smoothness descent complete; production frontier is fppf-to-fpqc geometry)

This is the newest authoritative checkpoint. A fresh global R1--R7 rescan was
performed before choosing work. R1A/R1B/R1C, R2A, R4, R5, R6 and R7 currently
terminate in intended-object/source-specific or deliberately imported
theorems. In particular, the quotient-indexed R2A chain is correctly attached
through `TargetMAE3QuotientIndexedBridge`, and its sole remaining object is the
source-specific isomorphism from the descended group over `Z_(p)` to the Hodge
integral model. The current generic carriers do not determine that
isomorphism. R3 remained globally highest leverage on readiness and expected
proof cost: it is a production prerequisite, removes a genuine mathematical
assumption, and was one standard cotangent theorem from completion. Neither R2
nor R3 is yet a direct import of `TargetMSpine`; R3 wins here by readiness, not
by shorter import distance.

Mathematical progress in
`RequestProject/Foundations/ExtensionCotangentBaseChange.lean`:

* `bcKerMapT_bijective` phrases the already-proved kernel base change directly
  on the actual `T`-extension `bcExt`.
* `bcTensorCotangentInvFun`, its generator formula, and
  `bcExtCotangentEquivT` reconstruct the conormal comparison on that same
  presentation. This is the quotient-level proof behind Mathlib's
  `tensorCotangent`, not a wrapper or a cross-phrasing cast.
* `bcExtH1CotangentEquiv` proves
  `(T tensor_R S) tensor_S H^1(L_{S/R}) = H^1(L_{(T tensor_R S)/T})` by
  tensoring the exact kernel sequence and using the conormal and Kahler
  comparisons. Stage 4 is closed.
* `smooth_of_smooth_baseChange` proves algebraic smoothness descends along a
  faithfully flat base change. Finite presentation descends by Mathlib;
  projectivity of differentials descends through flatness plus finite
  presentation; and vanishing of `H^1` is reflected by faithful flatness.
* `RingHom.Smooth.codescendsAlong_faithfullyFlat` packages the ring theorem.
* `smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact` proves the
  scheme-level fpqc descent instance through `HasRingHomProperty.descendsAlong`.

Failed approaches worth remembering:

1. Retyping `bcExtCotangentEquiv` from `bcExtOverBase.Cotangent` to
   `bcExt.Cotangent` still times out in `whnf`/`isDefEq` at one million
   heartbeats. Do not retry cross-phrasing bundled equivalences.
2. Transporting bijectivity of the old bundled equivalence into a newly typed
   `LinearEquiv` has the same failure. The successful route was to keep the
   canonical map on `bcExt` and transcribe the quotient inverse directly.
3. In the inverse proof, the two scalar actions that print identically use
   different hidden algebra instances. The successful proof states the
   `SMul.smul` equality explicitly and moves the scalar through the tensor via
   `TensorProduct.smul_tmul`; broad `rw [algebraMap_smul]` does not match.

Exact current production frontier. The Messing carrier supplies
`Flat proj.left`, `Surjective proj.left`,
`LocallyOfFinitePresentation proj.left`, and smoothness of
`pullback.snd proj proj`. The new scheme theorem applies to surjective + flat +
quasi-compact covers. `OverSchemeFppfDescent.lean` already records that the
projection is not known affine. Therefore `Smooth proj.left` is now blocked
only by the geometric passage from this fppf torsor to the fpqc hypothesis,
not by cotangent mathematics.

Exact next mathematical action: inspect the represented torsor comparison
`K x_S E ~= E x_A E` and the finite locally free vector-group carrier to prove
the torsor projection affine (hence quasi-compact). If the current carrier does
not expose enough descent data for affineness, formalize smooth descent along a
single surjective flat locally-finitely-presented morphism by covering its
source with affines, using openness of flat locally-finitely-presented maps,
and extracting finite subcovers over affine target opens. Then apply
`MorphismProperty.of_pullback_snd_of_descendsAlong` to
`universalVectorProjection_smooth_after_selfPullback` and remove `hproj` from
the production R3 theorems.

Global leverage verdict: this R3 branch remains highest leverage for the next
invocation, but only for the bounded geometric edge above. If affineness/fppf
descent exposes a major missing scheme-theory cone, record it and recompare the
independent R2A intended-model comparison and other source frontiers rather
than letting Lean engineering dominate.

Verification passed: `lake env lean
RequestProject/Foundations/ExtensionCotangentBaseChange.lean` and `lake build
RequestProject.Foundations.ExtensionCotangentBaseChange` (2792 jobs), with
`git diff --check` clean. Target M and its dependency chain are not complete;
no indispensable human input is required; neither completion marker was
created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: fppf smoothness descent and the R3 projection-smoothness edge are complete)

This is the newest authoritative checkpoint. The geometric obstruction in the
previous checkpoint is closed. A fresh global R1--R7 rescan was performed both
before this work and again after the production edge closed.

Mathematical progress:

* New module `RequestProject/Foundations/SmoothFppfDescent.lean` proves
  `VasiuICM.FlatBaseChange.smooth_of_pullback_snd_of_fppf`: if `q` is flat,
  surjective and locally of finite presentation, and the pullback of `f` along
  `q` is smooth, then `f` is smooth. There is no affineness or
  quasi-compactness assumption on `q`.
* The proof is the classical local refinement argument already formalized on
  the morphism-descent side. On every affine target chart,
  `exists_affine_refinement_of_fppf` produces a finite disjoint union of affine
  source opens whose map to the chart is affine, flat and surjective. The
  smooth pullback is transported through the factorization using
  `pullbackLeftPullbackSndIso`, then descended along that fpqc refinement by the
  faithfully-flat smoothness theorem from the preceding checkpoint. Target
  Zariski locality glues the result.
* `ActualHodgeMethodICarrier.universalVectorProjection_smooth` applies this to
  the actual Messing torsor. The torsor theorem was stated on the categorical
  pullback in `Over`; mapping its pullback square through `Over.forget` and
  using `IsPullback.isoPullback` transports smoothness to Mathlib's chosen
  scheme pullback, which is the input expected by the fppf descent theorem.
* Consequently `messingTotalSpace_smooth`, both affine-chart Lie base-change
  theorems, geometric Lie base change, and
  `messingLieTangent_isBaseChange` are unconditional on the production
  carrier. `dMessing_baseChange_of_universalComparison` also no longer takes a
  separate projection-smoothness input. `R3Regression.lean` now checks the
  unconditional projection and total-space theorems and the reduced
  `D_Messing` handoff.

Failed approaches worth remembering:

1. The underlying scheme of the chosen pullback in `Over S` is not
   definitionally Mathlib's chosen pullback of the underlying scheme
   morphisms, so `change Smooth (pullback.snd proj.left proj.left)` fails.
   Do not retry definitional unfolding. The successful bridge is
   `(IsPullback.of_hasPullback proj proj).map (Over.forget _)`, followed by
   `isoPullback_hom_snd` and cancellation of the isomorphism.
2. Proving the Messing projection affine was unnecessary and remains
   unsupported by the carrier. The correct mathematics is affine refinement
   of an fppf cover locally on its target, not an affineness assertion about
   the torsor itself.

Fresh global frontier verdict after closing R3 smoothness:

* R1A/R1B/R1C, R4, R5, R6 and R7 terminate at intended-object or named source
  theorems already recorded in the residual census.
* R3's next edge is no longer standard smoothness mathematics. It is the
  Mazur--Messing universal-vector-extension base-change theorem: existence of
  a universal extension after base change (`h'`) and the actual comparison
  `UniversalVectorExtensionBaseChangeStatement` (`hE`). The current generic
  `VectorExtension.baseChange` treats globally free vector groups and does not
  prove preservation of Messing universality for the locally free production
  object, so the present APIs do not derive this source theorem.
* R2A remains one source-specific comparison isomorphism between
  `IntegralQuotientIndexedAE3Data.descendedGroup` over `Z_(p)` and the
  Hodge-carried integral model. Unlike R3, this edge is already attached to
  the Target-M production tree by `TargetMAE3QuotientIndexedBridge` and is the
  last R2A object.

Exact current production frontier: the R3 smoothness assumption is gone. Of
the remaining plausible frontiers, the R2A quotient-indexed descended-group to
Hodge-model comparison is now globally highest leverage because it has the
shortest visible production path and closes an entire Target-M workstream;
however it is genuine source-specific mathematics, not determined by the two
generic carriers. The independent R3 frontier is the genuine Mazur--Messing
base-change theorem just described.

Exact next mathematical action: inspect the actual Hodge integral-model
coordinate object and the quotient-indexed descended Hopf algebra together,
and formalize the source comparison by constructing the Hopf-algebra
isomorphism (or by translating the precise Moonen/Vasiu comparison theorem
onto those two already-connected objects). Do not reopen common-base AE.3,
ambient compatibility/effectivity, or the now-closed smoothness branch. If the
Hodge carrier exposes no coordinate presentation from which that map can be
constructed, record the comparison as the genuine source theorem and move to
the independent Mazur--Messing base-change translation rather than adding
adapters.

Verification passed: `lake build
RequestProject.Foundations.SmoothFppfDescent`, `lake build
RequestProject.Vasiu.ActualHodgeMethodI`, and targeted Lean checking of
`RequestProject/Vasiu/R3Regression.lean`; the stronger
`lake build RequestProject` run reached 8650/8652 jobs with no failures before
its final two unrelated, long-running AE.3 family-overlap modules were stopped
to avoid spending the rest of the cycle on a non-production wait. Target M and
its dependency chain are not complete; no indispensable human input is
required; neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: smooth infinitesimal lifting closes the production Lie/Hodge exact sequence)

This is the newest authoritative checkpoint. A fresh global R1--R7 rescan was
performed before selecting work, and a second rescan was performed after the
major R3 theorem below closed.

Mathematical progress:

* `RequestProject/Crystalline/LieTangentAffineComparison.lean` now proves
  `Va3.Lie.lieTangentMap_surjective_of_smooth`: a smooth homomorphism of
  commutative group schemes over a local affine base is surjective on the
  intrinsic dual-number Lie tangent modules.
* This composes two mathematical pieces already present in that file. The
  proof chooses compatible smooth affine identity charts, applies formal
  smoothness of their coordinate-ring map to lift the target tangent point
  through the square-zero reduction `R[ε] -> R` with the source identity as
  prescribed reduction, and globalizes the resulting based point.
  Infinitesimal additivity follows from the proved local-base theorem.
* `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean` now proves
  `lieOfExtensionExact_of_smooth`. Thus a Messing extension with smooth
  projection has the actual short exact sequence
  `0 -> Lie(ker E) -> Lie(E) -> Lie(A) -> 0`; the categorical kernel property
  supplies the first two clauses and smooth lifting supplies surjectivity.
* `ActualHodgeMethodICarrier.messingLieSequence_exact` applies this theorem to
  the production extension using the projection smoothness proved in the
  preceding checkpoint. No tangent-surjectivity premise remains.
* `ActualHodgeMethodICarrier.intrinsicDualLieSequence` dualizes that exact
  sequence after deriving projectivity of `Lie(A)` from a smooth affine
  identity chart. The production carrier now has the actual Hodge-shaped short
  exact sequence
  `0 -> omega_A -> D_Messing -> Lie(ker E)^dual -> 0` with no caller-supplied
  Lie exactness or projectivity assumption.
* `R3Regression.lean` checks the unconditional production Lie-sequence edge.

Failed approaches worth remembering:

1. Do not try to obtain the production dual sequence by applying
   `intrinsicDualLieSequence_of_abelianUVE` to
   `H.universalVectorExtensionExists`. That existence witness is a named
   noncomputable definition and its `Exists.choose` object is not
   definitionally identified with `H.messingExtension` during elaboration.
   The successful proof dualizes `H.messingExtension` directly with
   `dual_shortExact_of_lieExact`; this is also the more precise production
   statement.
2. When proving the smooth tangent lift, do not seek a global affine source or
   target. `exists_smooth_affine_identity_chart_pair` supplies compatible
   identity charts, and the dual-number homeomorphism forces every based point
   into them.
3. The new theorem must be built before downstream direct `lake env lean`
   checks see it through imports; otherwise Lean reads the stale `.olean` and
   reports an unknown identifier. This is dependency compilation, not a
   mathematical obstruction.

Fresh global frontier verdict:

* R1A/R1B/R1C, R4, R5, R6 and R7 still terminate at intended-object or named
  source theorems recorded in the residual census.
* R2A remains the globally highest-leverage branch by direct production path:
  `TargetMAE3QuotientIndexedBridge` already attaches the descended
  quotient-indexed group to Target M, and only its comparison with the Hodge
  integral model remains. However the current exact carriers do not determine
  that map. The Hodge side exposes a rational point-group embedding and an
  abstract integral model but no integral action/closed immersion on the
  chosen lattice into its `GL`; it also supplies no identification of the
  Hodge lattice coordinate index with the AE.3 `G.Index`. Therefore the
  common-ambient hypotheses used by the existing schematic-closure uniqueness
  theorem cannot presently be constructed. This is genuine source-specific
  mathematics, not Lean engineering.
* The independent R3 frontier is now exactly Mazur--Messing scalar base change:
  existence of the universal extension after base change and
  `UniversalVectorExtensionBaseChangeStatement`. The newer finite-projective
  Ext^1 classification constructs the universal extension and the module
  vector-group API base-changes vector groups and linear maps, but there is no
  scalar-base-change construction for `VectorExtensionByGroup` and no theorem
  identifying the base-changed Ext^1 universal class. Hence this is also a
  genuine source theorem, not a ready consequence of current interfaces.

Exact current production frontier: R3 projection smoothness, total-space
smoothness, intrinsic Lie base change, Lie exactness, and the dual Hodge short
exact sequence are all closed. R2A remains globally highest leverage because
it is the final object on an already-connected Target-M branch, but it is
source-blocked by the missing integral Hodge representation/comparison just
described. R3's next independent source boundary is universal-vector-extension
base change.

Exact next mathematical action: translate the source-specific R2A comparison
onto the existing objects by constructing, from the intended Hodge embedding,
the integral closed immersion of the Hodge model into the lattice general
linear group and the coordinate identification with the quotient-indexed AE.3
ambient; then apply
`TargetMAE3Attachment.ofQuotientIndexedCompatibleGenericFibre` (or the sharper
generic-fibre-to-Hodge-group constructor). If the local Vasiu/Moonen source
does not provide those two pieces in a form representable by the current
carrier, move to the independent Mazur--Messing theorem and formalize scalar
base change of locally free `VectorExtensionByGroup` plus compatibility of the
natural Ext^1 classification, rather than adding comparison fields or adapter
gates.

Verification passed: `lake build
RequestProject.Crystalline.LieTangentAffineComparison`, `lake build
RequestProject.Crystalline.AbelianUniversalVectorExtension`, `lake build
RequestProject.Vasiu.ActualHodgeMethodI`, direct Lean checking of
`RequestProject/Vasiu/R3Regression.lean`, and `git diff --check`. Target M and
its required dependency chain are not complete; no indispensable human input
is required; neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: generic Messing projection smoothness and Lie/Hodge exactness are complete)

This is the newest authoritative checkpoint.  Because the preceding cycle
closed the production Lie/Hodge sequence, a fresh global R1--R7 rescan was
performed before selecting work.  A second rescan followed the generic
closure below.

Mathematical progress:

* `RequestProject/Crystalline/VectorExtensionUnderlyingTorsor.lean` now proves
  `MessingVectorExtension.proj_smooth` for every Messing vector extension.  The
  proof pulls the projection back along its own fppf cover, uses the torsor
  comparison with the product by the finite locally free vector kernel, and
  descends smoothness.  The categorical pullback in `Over` is transported to
  Mathlib's scheme pullback through its canonical pullback isomorphism.
* `lieTangentIsBaseChange_universalVectorExtension` and
  `dMessingAbelianUVE_baseChange_of_smooth` no longer take projection
  smoothness as an input; they install the new torsor theorem internally.
* `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean` now proves
  `lieOfExtensionExact` for every Messing extension over a local affine base.
  Thus the categorical kernel clauses and smooth infinitesimal lifting give
  the actual sequence `0 -> Lie(ker E) -> Lie(E) -> Lie(A) -> 0` with no
  external exactness premise.
* `intrinsicDualLieSequence_of_abelianUVE` derives projectivity of `Lie(A)`
  from a smooth affine identity chart and derives Lie exactness from
  `lieOfExtensionExact`.  Its callers now supply neither projectivity nor a
  `LieOfExtensionExactStatement`.  `hodgeSequence_of_dualComparison` in
  `DualAbelianQuarantine.lean` has the correspondingly reduced source
  boundary.
* `ActualHodgeMethodI` uses the generic projection-smoothness and Lie-exactness
  results, while `R3Regression.lean` verifies that the production projection,
  total space, Lie sequence, and `D_Messing` handoff are unconditional apart
  from the genuine universal-extension comparison.

Failed approaches and boundaries worth remembering:

1. Do not try to prove universal-vector-extension base change merely by
   applying `VectorExtension.baseChange`.  It constructs the transported
   extension, but initiality among extensions over the new base does not
   formally follow: an arbitrary target extension over the new base need not
   descend to the old base.  The missing assertion is compatibility of the
   natural Ext^1 classification (equivalently the Mazur--Messing coherent
   base-change theorem), not Lean object plumbing.
2. Do not attempt the R2A comparison from the current carriers alone.
   `IntegralQuotientIndexedAE3Data.G` and the Hodge cover are independent.  The
   latter supplies a rational point-group embedding, lattice bases, and an
   abstract integral model, but no integral representation/closed immersion
   into `X.integralAmbientGroup` and no identification of its finite lattice
   coordinates with the AE.3 index.  Consequently neither the rational
   compatibility diagram nor equality of schematic closures is derivable.
3. Do not reopen the common-base pilot, ambient chart compatibility, ambient
   kernel-map condition, or ambient global effectivity.  Those are closed
   legacy/regression infrastructure and do not supply the missing
   source-specific comparison.

Fresh global frontier verdict after the closure:

* R1A/R1B/R1C and R4--R7 still terminate at the intended-object or named
  source theorems recorded in the residual census; no nearer internally
  provable production edge appeared.
* R2A remains globally highest leverage by production path:
  `TargetMAE3QuotientIndexedBridge` already attaches the modern descended
  group to Target M, and a source comparison with the Hodge integral model
  would close that workstream.  It remains source-blocked by the absent
  integral Hodge representation/comparison data described above.
* R3 has lost its generic smoothness, tangent, Lie-exactness, projectivity, and
  dual-sequence premises.  Its exact remaining scalar-base-change frontier is
  `AbelianSchemeUniversalVectorExtensionExists` for the new base together with
  `UniversalVectorExtensionBaseChangeStatement`; proving it requires the
  source theorem that the universal Ext^1 class commutes with base change.

Exact current production frontier: R2A's quotient-indexed descended-group to
Hodge-integral-model comparison remains shortest-path and globally highest
leverage, but is not a theorem of the current structures.  The best
independent mathematical frontier is R3's Mazur--Messing universal
Ext^1/base-change theorem.  The generic Messing smoothness and Lie/Hodge
exactness branch is closed and must not be reopened.

Exact next mathematical action: translate the source comparison that places
the Hodge integral model as a closed subgroup of the AE.3 integral lattice
ambient and identifies its rational embedding with the quotient-indexed AE.3
generic fibre, then apply
`TargetMAE3Attachment.ofQuotientIndexedGenericFibreToHodgeGroup`.  If no local
source supplies those maps, continue independently in R3 by formalizing the
coherent `Ext^1` base-change isomorphism and proving that it carries the
identity/universal class to the identity/universal class; do not substitute a
bare base-changed extension for preservation of universality.

Verification passed: `lake build
RequestProject.Crystalline.VectorExtensionUnderlyingTorsor`, `lake build
RequestProject.Crystalline.AbelianUniversalVectorExtension`, `lake build
RequestProject.Crystalline.DualAbelianQuarantine`, `lake build
RequestProject.Vasiu.ActualHodgeMethodI`, direct checking of
`RequestProject/Vasiu/R3Regression.lean`, both UVE audit guards, and
`git diff --check`.  Target M and its dependency chain are not complete; no
indispensable human input is required; neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: finite-projective scalar extension is reduced to one coherent Ext-class equation)

This is the newest authoritative checkpoint.  A fresh global R1--R7 rescan
was performed because the preceding cycle closed a major generic Messing
base-change edge and had encountered the iterated-base-change associator as a
Lean-engineering-only obstruction.  R2A remains the shortest production path
but has no constructive readiness from the present independent carriers; R3
was therefore selected as the strongest independent mathematical frontier.

Mathematical progress:

* `VectorGroupPredicate.lean` now proves that `IsVectorGroup` and
  `IsVectorGroupLocally` are invariant under an actual group-scheme
  isomorphism over the base.
* `AbelianExtVecH1ProjectiveModule.lean` constructs the actual scalar-extended
  kernel comparison
  `ker(U)_{R'} ≅ V(R' ⊗_R N)`.  It consequently proves local vector-group
  structure for that kernel and constructs the actual base-changed Messing
  extension without the unresolved generic iterated-pullback associator.
* The same file packages this extension as a `VectorExtensionByGroup` with
  concrete kernel `V(R' ⊗_R N)`.  This places its class in the actual target
  quotient `ExtVecClassLF`, so the source compatibility theorem can now be
  stated as the mathematical equation it really is.
* `MessingVectorExtension.lean` proves that universality transports across an
  actual total-space isomorphism compatible with the quotient projection.  It
  also packages the canonical total-space isomorphism between two universal
  extensions directly from the two `ExistsUnique.choose` maps.
* `isUniversal_universalExtensionBaseChange_of_extClass_eq` proves that if
  coherent base change identifies the scalar extension of the source
  universal class with the target classification's identity class, then the
  actual scalar-extended extension is universal.  Equality in the actual Ext
  quotient produces an actual isomorphism of extensions, and universality of
  the target identity-class extension follows from its representing
  classification.
* `universalVectorExtensionBaseChange_of_extClass_eq` connects this result to
  the abelian production statement: the one Ext-class equation supplies
  preservation of universality, target-base UVE existence, and the actual
  `UniversalVectorExtensionBaseChangeStatement`.  Kernel base change, fppf
  exactness, target existence, and the final comparison are no longer
  independent assumptions on this finite-projective route.

Failed approaches and representation issues worth remembering:

1. Naming an explicit proof of
   `AbelianSchemeUniversalVectorExtensionExists` does not make
   `universalVectorExtension A h` definitionally equal to its witness:
   `Exists.choose` remains opaque.  Do not retry `rfl`, `change`, or `simpa`
   against that chosen extension.  The successful route compares universal
   total spaces by their canonical uniqueness isomorphism.
2. The proposition-valued theorem asserting existence of mutually inverse
   maps between universal extensions cannot be eliminated to construct a
   `GroupSchemeIsoOver` in `Type`.  The successful definition chooses the two
   maps separately from the universal properties' `ExistsUnique` values and
   proves their inverse equations by uniqueness.
3. The generic proof that `IsVectorGroupLocally` survives arbitrary base
   change remains blocked on a group-scheme iterated-pullback associator.  It
   is a Lean-engineering issue, not missing mathematics, and is bypassed on
   the production finite-projective route by the explicit symmetric-algebra
   comparison.  Do not let it displace the Ext-class theorem.
4. R2A still cannot be derived from current carriers: the Hodge integral model
   has neither a closed immersion into the quotient-indexed AE.3 lattice
   ambient nor the coordinate identification needed for the generic-fibre
   comparison.  The old common-base pilot and ambient global-effectivity work
   remain closed legacy infrastructure.

Fresh global frontier verdict:

* R1A/R1B/R1C and R4--R7 remain at the intended-object or named source
  theorems recorded by the residual census; no nearer internally provable
  production edge appeared.
* R2A remains globally highest leverage by dependency distance because
  `TargetMAE3QuotientIndexedBridge` already reaches the Target-M production
  tree.  Its missing Hodge/AE.3 comparison is a genuine source-specific
  theorem and has zero constructive readiness from current data.
* R3 is now the best independent actionable branch.  Its exact remaining
  mathematical boundary is no longer a generic universality assertion: it is
  the coherent-base-change equation
  `extClassLF (U_R') = Θ'_(V(R'⊗N))(id)`.  All consequences needed for the
  UVE production comparison are proved.

Exact current production frontier: R2A's quotient-indexed descended-group to
Hodge-integral-model comparison remains the shortest Target-M path and hence
globally highest leverage, but it is source-blocked by absent integral
representation/comparison data.  On the independently actionable R3 route,
the sole frontier is the Mazur--Messing coherent Ext-class equation above,
with a visible proved path from that equation through universality and target
existence to `UniversalVectorExtensionBaseChangeStatement`, then through
`ActualHodgeMethodI` and `TargetMSpine`.

Exact next mathematical action: formalize the scalar-extension map on the
actual quotient `ExtVecClassLF` for the concrete module kernel, and translate
the coherent-cohomology base-change naturality square for
`ExtVecNaturalRepresentationLF`.  Prove that this map sends
`D.representation.universalClass` (the identity of `V(N)`) to
`Θ'.universalClass` (the identity of `V(R' ⊗_R N)`), yielding exactly the
`hclass` input of
`universalVectorExtensionBaseChange_of_extClass_eq`.  Do not add `hbc`, target
existence, or the final UVE comparison as new data fields.

Verification passed: direct Lean checks of
`MessingVectorExtension.lean` and `AbelianExtVecH1ProjectiveModule.lean`, then
`lake build RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.R3Regression
RequestProject.Vasiu.TargetMSpine`, followed by `git diff --check`.  Target M
and its required dependency chain are not complete; no indispensable human
input is required; neither completion marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: the Messing extension base-changes and UVE comparison reduces to preservation of universality)

This is the newest authoritative checkpoint.  A fresh global R1--R7 rescan
was performed because the preceding cycle closed generic Messing smoothness
and Lie/Hodge exactness.  R2A was compared against every other production
frontier before the independent R3 scalar-base-change slice was selected.

Mathematical progress:

* `UniversalVectorExtensionProperties.lean` now proves
  `projBaseChange_isPullback`: the projection obtained by base-changing a
  categorical vector extension is the actual pullback of its original
  projection.  It also generalizes the exact-kernel construction to
  `VectorExtension.baseChangeOf`, allowing distinct source and target kernel
  predicates while preserving the previous globally-free specialization.
* `MessingVectorExtension.lean` now constructs
  `MessingVectorExtension.baseChange`.  Once the base-changed kernel is known
  to be a finite locally free vector group, the entire extension base-changes
  as mathematics: flatness, surjectivity and local finite presentation follow
  from the pullback square; these give the categorical epimorphism; and
  `baseChangeOf` proves the kernel universal property.  Thus scalar extension
  of the fppf-exact sequence is no longer missing.
* `AbelianUniversalVectorExtension.lean` now proves
  `universalVectorExtensionExists_of_isUniversal_baseChange`: if the
  constructed scalar extension remains universal, it itself supplies the
  universal-extension existence theorem over the new base.
* The same file proves
  `universalVectorExtensionBaseChange_of_isUniversal_baseChange`.  Uniqueness
  of universal Messing extensions constructs the actual group-scheme
  isomorphism in `UniversalVectorExtensionBaseChangeStatement`.  Consequently
  the comparison isomorphism is no longer an independent mathematical
  assumption: the genuine Mazur--Messing content is preservation of the
  universal property.

Failed approaches and representation issues worth remembering:

1. A bare `VectorExtension.baseChange` is not enough to prove universality;
   arbitrary extensions over the target base do not descend.  The successful
   work here constructs the exact sequence and reduces the comparison, but it
   does not pretend that construction proves initiality.
2. The standard theorem `IsVectorGroupLocally G ->
   IsVectorGroupLocally (G.baseChange g)` was attempted via the pullback of the
   witnessing Zariski cover.  The needed scheme associator is
   `pullbackLeftPullbackSndIso`, and its two projection formulas simplify, but
   the current group-scheme API has no iterated-base-change associator bundled
   as a `GroupSchemeIsoOver`.  Proving its multiplication compatibility became
   a Lean-engineering associator calculation.  Do not retry mere definitional
   unfolding; either prove that reusable group associator directly from both
   projections or use the module-vector-group comparison on the specific
   finite-projective universal kernel.
3. R2A remains non-constructible from the present carriers: the Hodge model
   still lacks the integral closed immersion and coordinate identification
   needed to compare it with the quotient-indexed AE.3 ambient.  No common-base
   or ambient-effectivity legacy work supplies those source data.

Fresh global frontier verdict after the new R3 edge:

* R1A/R1B/R1C and R4--R7 remain at their named intended-object/source
  theorems; none acquired a nearer internally provable edge.
* R2A remains globally highest leverage by production path, because its one
  source-specific comparison would close an already attached Target-M
  workstream.  It remains a genuine source boundary rather than an internal
  theorem of the two independent carriers.
* R3 is materially narrower.  Scalar extension of a Messing exact sequence,
  existence over the new base conditional on universality, and the resulting
  comparison isomorphism are proved.  The remaining source theorem is exactly
  that the scalar-extended universal class stays universal, naturally supplied
  by coherent/Ext^1 base change.  A smaller internal prerequisite is stability
  of `IsVectorGroupLocally` under arbitrary base change (or its
  finite-projective-module specialization).

Exact current production frontier: R2A's descended-group/Hodge-model
comparison remains shortest-path and globally highest leverage but
source-blocked.  The best independent actionable frontier is R3: first
discharge the finite-locally-free-kernel base-change fact on the actual
finite-projective representing module, then translate Mazur--Messing coherent
`Ext^1` base change to show the constructed extension is universal.  Once that
is proved, both target-base existence and
`UniversalVectorExtensionBaseChangeStatement` follow from the new theorems.

Exact next mathematical action: use the
`RelativeH1ProjectiveModuleDatum` presentation of the universal kernel.  Base
change its finite projective module to `R' tensor_R N`, use
`ModuleVectorGroup.baseChangeIsoModule` to identify the scalar-extended kernel
with the resulting locally free vector group, and formulate/prove naturality
of `ExtVecNaturalRepresentationLF` under this scalar extension.  The decisive
equation is that the identity classifying map goes to the identity classifying
map; this yields `IsUniversalMessingVectorExtension` for the extension already
constructed here.  Do not replace that equation by a caller-supplied final
comparison.

Verification passed: targeted Lean checking of
`UniversalVectorExtensionProperties.lean` and `MessingVectorExtension.lean`,
followed by `lake build
RequestProject.Crystalline.AbelianUniversalVectorExtension
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.R3Regression` and
`git diff --check`.  Target M and its dependency chain are not complete; no
indispensable human input is required; neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: one coherent Ext-class equation is the exact R3 production frontier)

This is the newest authoritative checkpoint.  It supersedes the immediately
preceding older scalar-base-change checkpoint.  The detailed record of this
invocation appears in the earlier checkpoint titled “finite-projective scalar
extension is reduced to one coherent Ext-class equation”; the exact final
state is summarized here so that the last checkpoint remains authoritative.

After a fresh global R1--R7 rescan, R2A remains shortest-path and globally
highest leverage because `TargetMAE3QuotientIndexedBridge` already enters the
Target-M production tree.  It remains a genuine source boundary with zero
constructive readiness: the current Hodge model supplies neither an integral
closed immersion into the quotient-indexed AE.3 lattice ambient nor the
coordinate identification needed for the generic-fibre comparison.  R1 and
R4--R7 remain at their named intended-object/source theorems.  R3 is therefore
still the best independent actionable mathematical branch.

This invocation proved the finite-projective R3 specialization.  The actual
base-changed kernel is identified with `V(R' ⊗_R N)` and is locally a vector
group; the actual base-changed Messing extension and its concrete
`VectorExtensionByGroup` presentation are constructed.  Universality is
proved invariant under an actual compatible extension isomorphism.  Equality
of the scalar-extended universal class with the target classification's
identity class now proves preservation of universality, target-base UVE
existence, and `UniversalVectorExtensionBaseChangeStatement`.  Hence the exact
production frontier is the single source equation
`extClassLF (U_R') = Θ'.universalClass`; no kernel, fppf-exactness,
universality, target-existence, or final-comparison premise remains alongside
it on this route.

Failed approaches to retain: `Exists.choose` remains opaque even for a named
existence witness, so canonical UVEs must be compared by uniqueness rather
than definitional equality.  A proposition-valued existential of inverse maps
cannot be eliminated to construct an isomorphism in `Type`; choose the two
universal arrows directly.  The generic iterated-base-change group associator
remains a Lean-engineering obstacle and is bypassed by the concrete module
comparison; do not reopen it while the Ext-class theorem is available.

Exact next mathematical action: construct scalar extension on the actual
quotient `ExtVecClassLF` for `V(N) -> V(R' ⊗_R N)`, state the coherent
base-change naturality square for the source and target
`ExtVecNaturalRepresentationLF`, and prove that it sends the source identity
class to the target identity class.  Feed precisely that equation to
`universalVectorExtensionBaseChange_of_extClass_eq`.  This branch remains the
highest-leverage independently actionable branch; R2A remains globally
highest leverage by dependency distance but source-blocked.

Verification passed: direct Lean checks of the two edited R3 modules, `lake
build RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.R3Regression
RequestProject.Vasiu.TargetMSpine`, and `git diff --check`.  Target M and its
required dependency chain are not complete; no indispensable human input is
required; neither completion marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: scalar extension on actual Ext classes and the production D_Messing handoff are complete)

This is the newest authoritative checkpoint.  The preceding invocation closed
a major R3 reduction, so a fresh global R1--R7 rescan was performed before
work, and another rescan was performed after the production handoff below was
closed.

Mathematical progress:

* `AbelianExtVecH1ProjectiveModule.lean` now scalar-extends every actual
  `VectorExtensionByGroup A V(N)` to an actual extension of `A_{R'}` by
  `V(R' ⊗_R N)`.  The construction uses fppf base change for the extension and
  the canonical symmetric-algebra comparison for the kernel.
* Scalar extension of total-space morphisms is proved compatible with the
  projections and with the automatically induced kernel maps.  Consequently
  an `IsoByLF` between source extensions scalar-extends to an `IsoByLF` between
  target extensions with the concrete tensor-product kernel identification.
* Therefore `extClassBaseChange` is now a well-defined map on the project's
  actual quotient `ExtVecClassLF`; it is not defined by choosing a
  representative.  Its value on the source universal class is proved to be
  the class of the actual scalar-extended universal extension.
* The canonical base change of an endomorphism of `V(N)` is constructed by
  conjugating its group-scheme base change through
  `V(N)_{R'} ≅ V(R' ⊗_R N)`, and the identity endomorphism is proved to map to
  the identity.
* `ExtClassCoherentBaseChange` now states the genuine Mazur--Messing
  naturality square at the representing object, for all endomorphisms rather
  than as a conclusion-shaped equality of chosen UVEs.  Its identity
  specialization proves that the source universal Ext class maps to the
  target universal Ext class.
* That naturality square now proves preservation of universality, target-base
  UVE existence, and `UniversalVectorExtensionBaseChangeStatement`.  The
  comparison theorem was generalized over any chosen source UVE, so the
  actual Hodge carrier's supplied Messing extension can be used rather than a
  definitionally chosen relative-`H¹` representative.
* `ActualHodgeMethodI.lean` now imports the finite-projective classification
  route and proves `dMessing_baseChange_of_h1ProjectiveCoherent`.  Given the
  source theorem's relative-`H¹` classifications, `Hom(A,V)=0` inputs, and
  coherent naturality square, it constructs the target UVE witness, discharges
  the former caller-supplied `hE`, and concludes production `D_Messing` base
  change.

Failed approaches and representation issues worth remembering:

1. A theorem taking an arbitrary `[Algebra R R']` did not compose
   definitionally with `dMessing_baseChange_of_universalComparison`, because
   that theorem installs the algebra structure induced by its explicit ring
   homomorphism.  The successful production theorem quantifies the
   classification data under exactly that induced algebra instance.
2. The earlier `Exists.choose` opacity and Prop-to-Type elimination failures
   remain relevant; canonical UVE choices are still compared by uniqueness,
   not by definitional equality.
3. The generic iterated-pullback group associator remains a Lean-engineering
   issue.  It is not on the production path: the finite-projective
   symmetric-algebra comparison bypasses it completely.
4. Do not collapse coherent naturality back to a caller-supplied equality of
   chosen UVE total spaces.  The actual source boundary is the naturality
   square for the coherent `Ext¹` classification, together with existence of
   the two classifications.

Fresh global frontier verdict:

* R2A remains globally highest leverage by literal dependency distance into
  `TargetMSpine`: `TargetMAE3QuotientIndexedBridge` is already attached.  It
  remains source-blocked because the Hodge carrier contains no integral closed
  immersion into the quotient-indexed AE.3 ambient and no coordinate
  identification from which the comparison theorem could be constructed.
* R3 now has a literal production edge into `ActualHodgeMethodI`.  All internal
  scalar-extension and UVE-comparison mathematics on the finite-projective
  route is closed.  Its remaining boundary is the genuine source package:
  finite-projective relative-`H¹` classifications over source and target,
  EGA/Mumford structure-sheaf constancy `f_*O_A = O_S` (already translated in
  the tree to `AbelianToLocallyFreeVectorGroupHomZero`), and Mazur--Messing
  coherent base-change naturality.
* R1A/R1B/R1C and R4--R7 remain at their intended-object or named-source
  theorems (Deligne/Shimura semantics, good embedding, Weil restriction,
  central descent, canonical lifts, normalization/pro-etale geometry, and the
  Va3/Va6 transfer theorem).  No closer internally constructible frontier
  appeared in the post-closure rescan.

Exact current production frontier: R2A is still the shortest and globally
highest-leverage Target-M frontier, but it is a genuine source-specific
comparison boundary with no constructive inputs in the current carriers.  R3
is no longer blocked by Lean engineering or by an abstract UVE comparison;
its exact frontier is formalizing the coherent-cohomology source theorem that
constructs the relative-`H¹` classifications and proves their scalar-extension
naturality, plus the classical `f_*O_A = O_S` theorem that discharges the two
`Hom(A,V)=0` inputs.

Exact next mathematical action: formalize the source theorem for relative
coherent `H¹` of the actual abelian scheme—finite projectivity, its
base-change isomorphism, and the natural classification
`Hom(V((R¹f_*O_A)^∨),V) ≃ Ext(A,V)`—then prove that the classification square
commutes with the now-constructed `extClassBaseChange`.  Independently, use
the existing `StructureSheafConstancy` translation when an EGA/Mumford
`f_*O_A = O_S` supplier is introduced; do not reintroduce `hE`, target UVE
existence, or an equality of chosen extensions as source fields.  This R3
branch is now source-boundary work; R2A should be reconsidered first if its
missing integral Hodge representation data appears.

Verification passed: direct Lean checking of
`AbelianExtVecH1ProjectiveModule.lean` and `ActualHodgeMethodI.lean`, targeted
builds of `RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and `RequestProject.Vasiu.TargetMSpine`,
and `git diff --check`.  Target M and its required dependency chain are not
complete; no indispensable human input is required; neither completion marker
was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: production R3 rigidity assumptions now expose exactly `f_* O_A = O_S`)

This is the newest authoritative checkpoint.  The preceding invocation closed
the scalar-extension theorem on actual Ext classes and the production
`D_Messing` handoff, so this invocation began with a fresh global R1--R7
frontier rescan rather than assuming R2A/AE.3 remained the only useful branch.

Fresh global frontier rescan:

* R2A is still the shortest literal dependency path into `TargetMSpine`, since
  `TargetMAE3QuotientIndexedBridge` is already in the production tree.  It is
  not currently constructible: neither carrier provides the source-specific
  integral closed immersion of the Hodge cover into the quotient-indexed AE.3
  ambient or the coordinate comparison on the generic fibre.  The old
  common-base pilot and ambient effectivity objects remain closed legacy
  infrastructure and were not reopened.
* R3 has the clearest production theorem already connected to an actual
  Target-M carrier.  Its scalar extension, Ext-class quotient, universality,
  target UVE existence, and final comparison are now internal.  Its remaining
  hypotheses are source theorems: relative coherent `H^1` classification and
  base-change naturality, plus `f_* O_A = O_S` for the source and target
  abelian schemes.
* R1 is still at Deligne/good-embedding/Weil-restriction source mathematics;
  R4 is still at the intended leaves and central-descent theorems; R5 is still
  at the toric class-field and canonical-lift theorems; R6/R7 are still at
  normalization, pro-etale/ICM geometry, and the Va3/Va6 transfer theorem.
  None has a nearer proved carrier feeding `TargetMSpine` than R2A or the
  production R3 theorem.
* The apparent faithful-flat Hopf-ideal descent route on the reductive side
  was checked against its exact definition.  `HopfIdeal.BaseChangeDescent`
  asserts that **every** Hopf ideal in `S tensor_R A` is extended from `A`.
  Faithful flatness proves only extension--contraction for ideals that start
  downstairs (`Ideal.comap_map_eq_self_of_faithfullyFlat`).  An arbitrary
  upstairs subgroup needs an effective descent datum and need not descend.
  Therefore this blanket claim is not a missing standard theorem of faithful
  flatness and must not be attacked by more Lean representations.  A correct
  future use must add and effectivize an actual descent datum.

Mathematical progress:

* `ActualHodgeMethodI.lean` now imports the already-proved general-base
  structure-sheaf constancy result and strengthens
  `dMessing_baseChange_of_h1ProjectiveCoherent` at its production interface.
* The theorem no longer asks the source package for two conclusion-shaped
  propositions `AbelianToLocallyFreeVectorGroupHomZero`.  Instead it asks for
  `StructureSheafConstancy` of the actual source abelian scheme and its actual
  scalar extension.  This is the affine-open formulation of the classical
  EGA/Mumford theorem `f_* O_A = O_S` supported by the pinned library.
* Both Hom-to-vector-group vanishing theorems are derived internally via
  `abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy`.  The
  resulting target UVE witness is constructed from the target relative-`H^1`
  representation; coherent Ext-class naturality proves universality and the
  comparison with the actual source Messing extension; the theorem then
  concludes production `D_Messing` base change.
* Thus two genuine Target-M assumptions have been translated from a derived
  rigidity conclusion to the exact classical source theorem.  No adapter,
  audit gate, target-existence premise, or chosen-UVE equality was added.

Failed approaches and boundaries worth retaining:

1. Do not infer `HopfIdeal.BaseChangeDescent` from
   `[Module.FaithfullyFlat R S]`.  The former is essential surjectivity of
   scalar extension on arbitrary upstairs closed subgroups and is false
   without descent data; the latter only reflects downstairs ideals after
   extension.
2. The generic iterated-pullback group associator remains an irrelevant
   Lean-engineering obstacle.  The finite-projective symmetric-algebra route
   bypasses it and remains the production implementation.
3. The current Mathlib snapshot has no direct-image theory for quasi-coherent
   sheaves or ready Stein-factorization/cohomology-and-base-change theorem.
   Therefore proving `StructureSheafConstancy` for every `AbelianSchemeCore`
   is genuine EGA source mathematics, not a simplification of the already
   formalized affine-open definition.

Exact current production frontier: R2A remains globally highest leverage by
dependency distance but source-blocked by the missing integral Hodge
representation and coordinate comparison.  R3 is the best independent
production branch and is now source-boundary-only.  Its exact remaining
package is (i) finite-projective relative `H^1` classifications over the
source and scalar-extended bases, (ii) their naturality square against the
proved `extClassBaseChange`, and (iii) EGA/Mumford
`StructureSheafConstancy` for those two actual abelian schemes.  The former
Hom-zero assumptions are no longer part of the production frontier.

Exact next mathematical action: formalize the affine-open EGA theorem for an
`AbelianSchemeCore`: for each affine open `U` of the base, pass to the actual
base-changed abelian scheme over `U`, prove that its proper smooth
geometrically connected structure morphism has
`Gamma(U, O_U) -> Gamma(A_U, O_{A_U})` an isomorphism (the Stein
factorization/connected-fibres step), and identify that map with the `appLE`
appearing in `StructureSheafConstancy`.  In parallel project priority, if the
missing R2A integral representation data appears, switch immediately to its
source-specific descended-group/Hodge-model comparison because that remains
the shorter Target-M edge.  Absent such new carrier data, R3 remains the
highest-leverage independently actionable mathematical branch, although the
next theorem is a substantial genuine source theorem rather than Lean
engineering.

Verification passed: direct Lean checking of
`ActualHodgeMethodI.lean`, followed by `lake build
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.R3Regression
RequestProject.Vasiu.TargetMSpine`.  Target M and its required dependency chain
are not complete; no indispensable human input is required; neither marker was
created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: field-base rigidity is a theorem; R6 is again the exact global production frontier)

This is the newest authoritative checkpoint.  The previous cycle reached the
general-base EGA/Stein-factorization boundary, so a fresh global R1--R7 rescan
was performed before selecting work.

Global frontier rescan:

* R6 is globally highest leverage.  `Va3Lemma623TransferTheorem D` is the
  literal mathematical premise consumed by `TargetMSpine`.  The relative
  target normalization is already constructed internally.  Its first missing
  source object is `D.TargetGenericFunctoriality`: the actual morphism from the
  target generic Shimura variety to the scalar extension of the base generic
  Shimura variety, induced by `targetToBase`, level compatibility, the reflex
  inclusion and the prime above it.  After that, the genuine remaining Va3/Va6
  content is selection of the open-and-closed component, pro-etale
  factorization of the constructed normalization, and transfer of the actual
  generic-fibre and healthy-regular extension-property clauses proving the
  target ICM statement.
* R2A remains close in the auxiliary production graph through
  `TargetMAE3QuotientIndexedBridge`, but the attachment augments an already
  supplied Target-M input; it does not construct the R6 transfer premise.
  Its own comparison also remains source-blocked by the absent integral Hodge
  representation and coordinate identification.
* R1 still requires the larger nontrivial Deligne/good-embedding/Weil-
  restriction construction cone.  R4 and R5 remain at classical-leaf/central
  descent and canonical-lift/class-field source theorems.  R7 is the consumer.
* R3 has substantial actual mathematics, but import-direction inspection
  confirms that `ActualHodgeMethodI` is downstream of `TargetMSpine`; only its
  regression modules import it.  It is therefore not presently a supplier of
  the literal endpoint premise.  R3 can still remove required Hodge-method
  mathematics, but it must not be described as globally closer than R6 until
  a forward Hodge/ICM edge consumes it.

Mathematical progress:

* `AbelianConstancyProperFieldBase.lean` now proves
  `AbelianSchemeCore.structureSheafConstancy_over_field` for every actual
  abelian scheme over `Spec K`.  Every open of `Spec K` is empty or the whole
  space.  The empty-open comparison is an isomorphism between zero section
  rings, while the whole-space comparison is the already-proved theorem
  `AbelianSchemeCore.isIso_appTop`.
* Consequently `f_* O_A = O_{Spec K}` is now derived solely from the actual
  smoothness, properness and geometrically connected fibres of
  `AbelianSchemeCore`; no total-space integrality, Hom-to-vector-group
  rigidity, or structure-sheaf hypothesis is supplied by the caller.
* `ActualHodgeMethodI.lean` now proves
  `dMessing_baseChange_to_field_of_h1ProjectiveCoherent`.  For every actual
  ring map from the Target-M local base to a field, the target scalar-extended
  abelian scheme automatically supplies `StructureSheafConstancy`.  The
  production `D_Messing` comparison therefore no longer takes a target
  `f_* O = O` premise in the generic-fibre/residue-field slice.  It constructs
  the target UVE and its comparison from the target relative-`H^1`
  representation and the coherent Ext-class naturality square.

Exact R3 field-slice boundary after this theorem: only source-base
`StructureSheafConstancy`, the source and target finite-projective relative
`H^1` classifications, and their coherent base-change naturality remain.  The
target rigidity/structure-sheaf theorem has been removed completely for field
targets.  For arbitrary local target rings, the two general-base EGA
structure-sheaf theorems remain genuine source mathematics.

Failed approaches and representation details worth retaining:

1. The new classification methods index their target by a bundled
   `CommRingCat`, so field specializations must use
   `R' := CommRingCat.of K`, not the unbundled type `K`.
2. A direct Lean check of a consumer can read a stale imported `.olean` after
   a source declaration is added.  Rebuilding the changed field-base module
   before checking `ActualHodgeMethodI` resolved the apparent unknown constant;
   this was build ordering, not a mathematical or elaboration obstruction.
3. Do not try to construct R6 generic Shimura functoriality from the current
   `ModelGeometryBoundary` by category theory alone.  That boundary chooses
   the generic Shimura schemes independently, so `targetToBase` and level
   containment do not determine a scheme morphism without translating the
   actual Shimura-variety functoriality theorem.

Exact current production frontier: construct `Va3Lemma623TransferTheorem D`,
starting with the source theorem `D.TargetGenericFunctoriality`.  R6 remains
globally highest leverage because it is the only branch that removes the
literal premise of `TargetMSpine`.  R3 was the highest-leverage executable
internal branch in this invocation because its field argument was already
represented by actual schemes and removed a real mathematical assumption; the
completed field slice does not change the global R6 ordering.

Exact next mathematical action: translate generic Shimura functoriality for
the carried morphism of Shimura pairs and compatible hyperspecial levels into
an actual morphism
`D.targetGenericShimuraVariety.carrier -> pullback
D.baseGenericShimuraVariety.structureMorphism D.genericBaseMap`, prove that it
lies over the target generic base, and establish the finite-level QC/QS facts.
Feed that morphism to the already-constructed `targetGenericToBaseChange` and
relative normalization.  Then formalize the Va3 Lemma 6.2.3/Va6 Proposition
2.4.3 component theorem: the normalization factors pro-etale over an
open-and-closed component and inherits the healthy-regular extension property.
Do not put the component, pro-etale, normalization, or ICM conclusions into
the functoriality datum.

Verification passed: direct Lean checks of
`AbelianConstancyProperFieldBase.lean` and `ActualHodgeMethodI.lean`, followed
by the targeted build of
`RequestProject.Crystalline.AbelianConstancyProperFieldBase`,
`RequestProject.Vasiu.ActualHodgeMethodI`,
`RequestProject.Vasiu.R3Regression`, and
`RequestProject.Vasiu.TargetMSpine`, plus `git diff --check`.  Target M and its
required dependency chain are not complete; no indispensable human input is
required; neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: production Messing rigidity reduced to the sharp affine global-sections theorem)

This is the newest authoritative checkpoint.  Because the preceding cycle
closed the field-base structure-sheaf theorem and a production edge, the work
began with a fresh global R1--R7 frontier rescan.

Global frontier rescan:

* R6 remains the globally highest-leverage production frontier.
  `Va3Lemma623TransferTheorem D` is still the literal premise consumed by
  `ActualTargetMSpineInput`/`TargetMSpineInput`.  Its first absent mathematical
  object remains `D.TargetGenericFunctoriality`, followed by the Va3 6.2.3 / Va6
  2.4.3 open-and-closed-component, pro-etale, and healthy-regular transfer
  theorem.  The repository contains the relative normalization construction,
  but not the Shimura-variety functoriality theorem that produces its generic
  map.
* R2A is connected to the production tree through
  `TargetMAE3QuotientIndexedBridge`, but the comparison attachment augments an
  already supplied Target-M input and cannot construct the R6 transfer
  premise.  Its quotient-indexed descended group/Hodge integral-model
  comparison remains source mathematics.
* R1 remains a larger Deligne/good-embedding/nontrivial Weil-restriction cone.
  The tempting split algebra `Q x Q` test is not a production discharge: the
  carried coefficient is required to be a totally real *field*.  R4 and R5
  remain at their classical source theorems.  R3 is downstream of
  `TargetMSpine`, but still contains executable required Hodge-method
  mathematics.  R7 remains the consumer.

Mathematical progress:

* `ActualHodgeMethodICarrier.dMessing_baseChange_of_h1ProjectiveCoherent` now
  takes, on the source and scalar-extended target, exactly
  `IsIso (A.hom.appTop)`: the theorem `Gamma(S,O_S) -> Gamma(A,O_A)` for an
  abelian scheme over an affine spectrum.  It no longer assumes
  `StructureSheafConstancy`, i.e. the stronger comparison on every affine
  open.
* This sharpening is mathematically sufficient because both production bases
  are affine spectra and
  `abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop` proves the exact
  Mazur--Messing rigidity needed by the relative-`H^1` construction.  The
  source and target UVE witnesses and the base-change comparison are still
  constructed internally from the classifications and their coherent
  naturality square.
* `dMessing_baseChange_to_field_of_h1ProjectiveCoherent` now uses the already
  proved unconditional `AbelianSchemeCore.isIso_appTop` on the actual
  field-valued base change.  Thus its caller supplies no target rigidity or
  all-open structure-sheaf theorem; the only source-side rigidity premise is
  the single global-sections isomorphism over the Target-M local ring.

Exact R3 production boundary after this theorem:

* For a field target: source `IsIso (A.hom.appTop)`, source and target
  finite-projective relative-`H^1` classifications, and their coherent
  base-change naturality remain.  Target rigidity is a theorem.
* For an arbitrary local target: the analogous single target
  `IsIso (A'.hom.appTop)` also remains.  Neither side requires an all-open
  `f_* O = O` datum at this interface.
* Eliminating the source `IsIso` over the actual localization of the reflex
  number field is now precisely the proper/coherent-direct-image (Stein)
  theorem `Gamma(A,O_A) = R`.  Existing Mathlib APIs prove the field case and
  integrality of the global-section map for a universally closed morphism,
  but do not yet provide proper pushforward coherence/base change over this
  local domain.  A proof must formalize that source mathematics, for example
  via Stein factorization or fibrewise constancy plus reducedness/flatness; it
  cannot be obtained merely by reusing the field theorem.

Failed approaches worth remembering:

1. Do not spend a cycle proving split Weil restriction over `Q x Q` as if it
   discharged R1C.  It is useful test mathematics but cannot inhabit the
   production `totallyRealField : NumberField` field.
2. The target normalization cannot presently be proved finite merely from
   its constructed integrality.  The required finite generic extension/map is
   part of the missing Shimura functoriality/source theorem; adding it as a new
   premise would only move the R6 boundary.
3. Properness, a section, and connected geometric fibres prove the desired
   global-section isomorphism over a field with the present APIs.  Over the
   actual local ring they do not by themselves yield a Lean term without the
   proper direct-image/Stein argument.  Keep the sharp `IsIso appTop` boundary
   rather than restoring the stronger all-open sheaf assumption.

Exact current production frontier: construct `Va3Lemma623TransferTheorem D`,
beginning with the genuine source theorem `D.TargetGenericFunctoriality`.
R6 remains globally highest leverage because it removes the literal premise
of `TargetMSpine`.  The R3 branch just advanced is not globally closer than R6;
it was selected as the strongest executable internal mathematical reduction
while the R6 generic Shimura morphism remains absent source theory.

Exact next mathematical action: formalize generic Shimura functoriality for
the carried morphism of Shimura data and compatible hyperspecial levels,
producing the morphism from the selected target generic Shimura variety to the
base change of the selected base generic Shimura variety and proving its
over-base, quasi-compact, and quasi-separated clauses.  Compose it with the
already constructed relative normalization and prove the Va3/Va6 theorem that
the appropriate open-and-closed normalization component is pro-etale and
inherits the healthy-regular extension property.  If advancing the independent
R3 mathematical cone instead, the exact next theorem is
`IsIso (H.abelianScheme.hom.appTop)` over
`I.data.basePrime.localRing`, proved by proper coherent direct image/Stein
factorization, not by another rigidity wrapper.

Verification passed: direct `lake env lean` on
`RequestProject/Vasiu/ActualHodgeMethodI.lean`, followed by
`lake build RequestProject.Vasiu.ActualHodgeMethodI
RequestProject.Vasiu.R3Regression` (8137 jobs).  Target M and its dependency
chain are not complete; no indispensable human input is required; neither
completion nor needs-user marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: source `Gamma(A,O_A)=R` proved over the actual normal local domain)

This is the newest authoritative checkpoint.  It supersedes the preceding
claim that the source global-sections isomorphism necessarily required a new
proper-pushforward/Stein-factorization API: a shorter generic-density argument
has now proved it.

Two fresh global R1--R7 rescans were performed in this invocation: one before
selecting work because the preceding cycle closed a production edge, and one
after closing the normal-domain theorem below.  The global ordering is
unchanged.

Global frontier rescan:

* R6 remains the only literal endpoint premise.  `TargetMSpine` consumes
  `Va3Lemma623TransferTheorem D`, whose first absent source object is still
  `D.TargetGenericFunctoriality`.  The current corrected carrier already
  constructs the relative target normalization and proves its morphism
  integral.  It also proves that the Hodge-cover normalization after target
  prime base change is integral, surjective, and a concrete Vasiu pro-etale
  cover.  What is not formal consequence is the source identification which
  selects the target generic cover/open-and-closed component and transfers the
  healthy-regular extension property.  This is precisely the Va3 6.2.3 / Va6
  2.4.3 mathematics.
* R2A remains connected through `TargetMAE3QuotientIndexedBridge`, but its
  source-specific descended-group/Hodge-integral-model comparison only
  augments an already supplied spine input and does not construct the R6
  transfer theorem.
* R1 still has the larger nontrivial good-embedding/Weil-restriction cone; the
  split `Q x Q` calculation does not inhabit the required number field.  R4
  and R5 remain at their classical leaf/central descent and
  canonical-lift/class-field source theorems.  R7 is the consumer.
* R3 remains downstream: `ActualHodgeMethodI` imports `TargetMSpine`, while
  only R1/R3 regression modules import `ActualHodgeMethodI`.  The work below
  removes genuine required Hodge mathematics but does not change the literal
  endpoint ordering.

Mathematical progress:

* `RingHom.bijective_of_isIntegral_of_fraction_square` proves the algebraic
  normality lemma used by the source argument.  If an integral extension
  `R -> B` embeds compatibly into a ring identified with `Frac(R)`, then for
  integrally closed `R` the extension is an isomorphism.
* `Scheme.isIso_appTop_of_universallyClosed_of_flat_of_generic` proves the
  relative `H^0` theorem: for an integrally closed domain `R`, a flat,
  universally closed `X -> Spec R` with
  `Gamma(X_K,O)=Frac(R)` satisfies `Gamma(X,O)=R`.  The proof uses the actual
  generic inclusion `Spec Frac(R) -> Spec R`: it is
  scheme-theoretically dominant, its pullback along the flat structure map is
  still scheme-theoretically dominant, and hence restriction of global
  functions to the generic fibre is injective.  Properness supplies
  integrality of the global-section ring and integrally closedness finishes
  the descent.
* `AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain` applies that
  theorem to every actual abelian scheme over a normal domain.  Its generic
  fibre is the actual base-changed abelian scheme, whose global-section
  theorem over `Frac(R)` was already proved.  Smoothness supplies flatness and
  properness supplies universal closedness.
* The actual Target-M source ring
  `I.data.basePrime.localRing = Localization.AtPrime v` has the required
  domain and integrally-closed instances.  Consequently
  `ActualHodgeMethodICarrier.dMessing_baseChange_of_h1ProjectiveCoherent` no
  longer takes any source rigidity/global-sections premise.  It derives
  `Hom(A,V)=0` from the new theorem internally.
* `dMessing_baseChange_to_field_of_h1ProjectiveCoherent` now takes no source or
  target rigidity premise.  The source is handled by normal-domain descent and
  the field-valued target by `AbelianSchemeCore.isIso_appTop`.

Exact R3 production boundary now:

* For a field target, the only inputs to the production `D_Messing`
  base-change theorem are the source finite-projective relative-`H^1` datum,
  its scalar-extended target representation, and the coherent Ext-class
  base-change naturality square.  Both rigidity assumptions and both UVE
  existence/comparison assumptions are gone.
* For an arbitrary local target ring, the same classification/coherence data
  remain together with only the target `IsIso (A'.hom.appTop)` theorem.  The
  source theorem is unconditional.  When the target is itself an integrally
  closed domain, the new normal-domain theorem can discharge that last target
  rigidity as well; no new wrapper was added because the field slice is the
  current generic-fibre consumer.
* The next genuine R3 mathematics is therefore the source-relative
  finite-projective `H^1` classification and its coherent scalar-extension
  theorem, not another Hom-zero or structure-sheaf argument.

Failed approaches and Lean facts worth remembering:

1. The earlier conclusion that `Gamma(A,O_A)=R` required formalizing full
   Stein factorization was too pessimistic.  For this smooth proper situation,
   flat pullback preserves scheme-theoretic dominance of the generic
   inclusion, giving the required injection on global sections.  Reuse this
   normal-domain theorem rather than reopening all-open
   `StructureSheafConstancy`.
2. The `IsSchemeTheoreticallyDominant.pullbackFst` instance needs the generic
   inclusion both quasi-compact and scheme-theoretically dominant and the
   structure map flat.  Its `app_injective top` is the exact global-section
   restriction injection.
3. Inside the dotted declaration namespace `RingHom`, root-level
   `IsIntegral` lemmas must be qualified as `_root_.IsIntegral`; otherwise
   Lean resolves `RingHom.IsIntegral`.
4. As before, direct checking of an importing file can see a stale `.olean`.
   Building `AbelianConstancyProperFieldBase` before rechecking
   `ActualHodgeMethodI` resolved the apparent unknown declaration.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`, starting with the actual source theorem
`D.TargetGenericFunctoriality` for the carried Shimura morphism and compatible
hyperspecial levels.  R6 remains globally highest leverage and the branch
which removes the literal `TargetMSpine` premise.  R3 is no longer blocked by
source rigidity, but remains downstream and therefore is not globally highest
leverage.

Exact next mathematical action: translate Shimura-variety functoriality into
the morphism
`D.targetGenericShimuraVariety.carrier -> pullback
D.baseGenericShimuraVariety.structureMorphism D.genericBaseMap`, prove its
over-base, quasi-compact, and quasi-separated clauses, and use it to identify
the appropriate component of the constructed target normalization with the
component reached from `D.coverNormalizationOverTargetPrime`.  Then prove that
component is open and closed, its target normalization map is pro-etale, and
the healthy-regular extension property transfers, yielding the actual target
ICM.  If advancing the independent R3 cone while this source Shimura theorem
is unavailable, formalize the finite-projective relative-`H^1` representation
of extensions of the actual abelian scheme and prove its coherent base-change
naturality; source and field-target rigidity must not be reintroduced.

Verification passed: direct Lean checks of
`AbelianConstancyProperFieldBase.lean` and `ActualHodgeMethodI.lean`, followed
by the targeted build of
`RequestProject.Crystalline.AbelianConstancyProperFieldBase`,
`RequestProject.Vasiu.ActualHodgeMethodI`, and
`RequestProject.Vasiu.R3Regression` (8137 jobs), plus `git diff --check`.
Target M and its required dependency chain are not complete; no indispensable
human input is required; neither marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: source Ext¹ representation recovered from the actual universal extension)

This is the newest authoritative checkpoint.  It supersedes the preceding R3
boundary which still listed a source finite-projective relative-`H¹` datum and
full coherent base-change naturality as independent production inputs.

A fresh global R1--R7 frontier rescan was performed before this work because
the preceding cycle closed the normal-domain global-sections theorem.  A
second comparison was made after closing the R3 theorem below.

Global frontier rescan:

* R6 remains the literal `TargetMSpine` production frontier:
  `Va3Lemma623TransferTheorem D`, beginning with
  `D.TargetGenericFunctoriality`.  The selected generic Shimura varieties in
  `ModelGeometryBoundary` are independent carried schemes and the present
  carrier has no operation induced by a morphism of Shimura data.  Therefore
  the required target-to-base-change generic morphism cannot be manufactured
  from current internal data.  Selecting the appropriate open-and-closed
  normalization component, proving its pro-etale property, and transferring
  healthy regularity remain genuine Va3 6.2.3 / Va6 2.4.3 source mathematics.
* R2A remains connected to production through
  `TargetMAE3QuotientIndexedBridge`, but the quotient-indexed descended group
  and the Hodge-cover integral model still have independent source-specific
  carriers.  Their comparison is genuine source mathematics and does not
  discharge the literal R6 spine premise.
* R1, R4, and R5 remain at their previously recorded source-theorem
  boundaries.  R7 is the consumer.  R3 is downstream of `TargetMSpine`, but
  unlike those source boundaries it still offered an executable mathematical
  reduction, so that reduction was selected without claiming that R3 had
  become the global literal frontier.
* The alternative R3 contracted-product route was also audited.  The current
  affine effective-descent implementation works over an affine base, whereas
  the actual abelian scheme is non-affine.  Constructing the quotient requires
  effective affine fpqc descent/gluing (or relative Spec) over that base.  This
  is a genuine scheme-theoretic/library boundary, not a reason to add another
  assumption wrapper.

Mathematical progress:

* `Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtension`
  constructs the complete source finite-projective relative-`H¹` datum from
  the actual chosen universal vector extension.  Its inputs are only source
  locally-free pushout representability, a finite projective module `N`, and
  an isomorphism from the actual universal kernel to `V(N)`.  Universality
  identifies the represented identity class, and the existing short-five
  argument upgrades this to the natural classification of all vector
  extensions.  Thus source Ext¹ representability is now a theorem, not a
  separate Target-M assumption.
* `ActualHodgeMethodICarrier.dMessing_baseChange_of_h1ProjectiveClass`
  strengthens the former coherent theorem over every normal local target.  It
  internally derives both source and target `Hom(A,V)=0` from the proved
  normal-domain global-sections theorem.  It consumes only the equality that
  scalar extension carries the actual source universal class to the target
  identity class; no naturality equation for every endomorphism is required.
* `ActualHodgeMethodICarrier.dMessing_baseChange_of_projectiveKernelClass`
  composes the new source construction with that theorem.  Its source inputs
  are now exactly pushout representability plus the finite-projective kernel
  identification.  It constructs the source relative-`H¹` datum, constructs
  the target UVE witness, proves the actual universal-extension comparison,
  and returns the production `D_Messing` scalar-extension isomorphism.
* `ActualHodgeMethodICarrier.dMessing_baseChange_to_field_of_projectiveKernelClass`
  is the field-valued production specialization.  It likewise requires no
  source Ext¹ representation, no rigidity assumption, no UVE existence
  assumption, no universal-extension comparison, and no full coherent
  naturality square.

Exact R3 production boundary now:

1. Prove locally-free contracted-product pushout representability for the
   actual abelian scheme (requiring effective affine fpqc descent/gluing over a
   non-affine base with the present representation).
2. Identify the kernel of the carried actual universal extension with
   `moduleVectorGroup R N` for a finite projective `R`-module `N`.  The carrier
   currently records only `IsVectorGroupLocally`; the reverse affine
   vector-bundle-to-module construction over the actual affine local base is
   not yet formalized.
3. Over the scalar-extended target, prove pushout representability and the
   natural Ext¹ classification represented by `R' ⊗_R N`, then prove the
   single universal-class equation.  The latter is the precise remaining
   Messing/cohomology base-change theorem.

Failed approaches and Lean facts worth remembering:

1. Do not attempt to construct `D.TargetGenericFunctoriality` merely from the
   current `ModelGeometryBoundary`: its selected schemes are not functorially
   related.  A generic Shimura-variety functoriality theorem or enriched source
   carrier is mathematically indispensable for that R6 step.
2. Do not reopen the common-base AE.3 pilot or ambient global effectivity; the
   quotient-indexed production bridge is already connected and those branches
   are legacy/regression infrastructure.
3. Three descriptions of the contracted product reach the same missing
   ingredient: affine fpqc descent/gluing over a non-affine base.  Record this
   as the scheme-theoretic boundary rather than letting a Lean-engineering-only
   representation monopolize the project.
4. When a theorem statement defines the source datum with `let D₁ := ...`, a
   proof must zeta-reduce it (`dsimp only`) before introducing the subsequent
   binders.  Direct checking of an importer may also need the defining module
   rebuilt to refresh its `.olean`.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`, beginning with the genuine source theorem
`D.TargetGenericFunctoriality`.  R6 remains globally highest leverage because
it removes the literal premise consumed by `TargetMSpine`; this invocation's
R3 theorem was the strongest executable internal mathematical reduction while
that source functoriality remains absent.

Exact next mathematical action: formalize the generic Shimura-variety
functoriality attached to the carried morphism of Shimura data and compatible
hyperspecial levels, yielding the over-base, quasi-compact, quasi-separated
morphism required by `D.TargetGenericFunctoriality`; then identify the reached
open-and-closed component of the target normalization and prove the Va3/Va6
pro-etale and healthy-regular transfer theorem.  If the absent source carrier
continues to prevent executable R6 work, the next independent R3 theorem is
the affine-local vector-bundle/module reconstruction which turns the actual
universal kernel's `IsVectorGroupLocally` witness into a finite-projective
module `N` and a `GroupSchemeIsoOver` with `moduleVectorGroup R N`; after that,
translate the target scalar-extension universal-class theorem.

Verification passed: direct `lake env lean` on
`RequestProject/Vasiu/ActualHodgeMethodI.lean`, followed by
`lake build RequestProject.Vasiu.ActualHodgeMethodI
RequestProject.Vasiu.R3Regression RequestProject.Vasiu.TargetMSpine`
(8137 jobs).  Target M and its required dependency chain are not complete; no
indispensable human input is required; neither completion nor needs-user
marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: the actual local universal kernel supplies its finite free representing module)

This is the newest authoritative checkpoint.  It supersedes the preceding R3
boundary which still required a finite-projective module `N` and an explicit
isomorphism from the actual universal kernel to `moduleVectorGroup R N`.

Fresh global R1--R7 rescans were performed both before selecting work and after
closing the local-kernel theorem below.  They were required because the prior
cycle closed a major source Ext¹ edge and had reached a genuine R6 source
boundary.

Global frontier rescan:

* R6 remains the only literal `TargetMSpine` premise:
  `Va3Lemma623TransferTheorem D`, beginning with
  `D.TargetGenericFunctoriality`.  `GenericShimuraVariety` currently contains
  only an independently selected scheme and its generic arithmetic structure
  map.  `ModelGeometryBoundary` supplies no functor from Shimura-data
  morphisms to scheme morphisms.  Moreover, the generic carrier records no
  finite-type or separatedness hypotheses from which the quasi-compact and
  quasi-separated fields of `GenericShimuraBaseChangeMap` could be derived.
  Thus neither the morphism nor even its auxiliary QC/QS clauses can be
  manufactured internally.  This remains genuine generic Shimura
  functoriality followed by the Va3 6.2.3 / Va6 2.4.3 open-and-closed,
  pro-etale, and healthy-regular transfer theorem.
* R2A is still attached to production through
  `TargetMAE3QuotientIndexedBridge`; its remaining quotient-indexed
  descended-group/Hodge-integral-model comparison is source-specific and does
  not remove the literal R6 premise.  The common-base pilot and ambient global
  effectivity remain closed legacy/regression branches.
* R1, R4, and R5 remain at their previously recorded classical source
  theorems; R7 remains the consumer.  R3 is downstream of `TargetMSpine`, but
  it again supplied an executable mathematical assumption reduction and was
  therefore advanced without changing the global literal ordering.

Mathematical progress:

* `VasiuICM.IsVectorGroup.of_baseChange_isIso` proves that vectoriality
  descends along an isomorphism of base schemes.  Starting from an isomorphism
  `G_T ≅ 𝔸(n;T)`, it constructs the actual composite
  `G -> G_T -> 𝔸(n;T) -> 𝔸(n;S)`.  The proof checks the identity and
  multiplication diagrams on the actual fibre products; it is not merely an
  isomorphism of underlying schemes.
* `VasiuICM.IsVectorGroupLocally.isVectorGroup_of_isLocalRing` proves the
  local-ring theorem needed by Target M.  In any open cover of `Spec R` for
  local `R`, choose a member meeting the closed point.  Every prime
  specializes to that point, hence the member's open range is all of
  `Spec R`; its open immersion is an isomorphism, and the preceding theorem
  descends the local vector-group trivialization.  This proves only the valid
  local-affine case, not the false arbitrary-base statement that all locally
  free vector groups are globally free.
* `Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal`
  applies that theorem to the actual universal kernel.  It chooses its finite
  rank `n`, takes the finite free module `R^n`, composes the kernel
  trivialization with `𝔸(n) ≅ V(R^n)`, and invokes the previously proved
  universal-extension/short-five construction.  The complete source
  finite-projective Ext¹ representation is now constructed from the carried
  UVE and source pushouts alone.
* `ActualHodgeMethodICarrier.dMessing_baseChange_of_localKernelClass` is the
  new strongest normal-local production theorem.  It no longer takes a
  module, finite/projective instances, or a kernel isomorphism.  Its sole
  source-side input is locally-free pushout representability.  On the target
  it consumes pushouts, the natural scalar-extended Ext¹ classification, and
  the single equality of the actual base-changed universal class with the
  target identity class.
* `ActualHodgeMethodICarrier.dMessing_baseChange_to_field_of_localKernelClass`
  is the corresponding field specialization.  It has no source module,
  projectivity, kernel-identification, rigidity, UVE-existence, UVE-comparison,
  or full endomorphism-coherence premise.

Exact R3 production boundary now:

1. Source: construct
   `VectorExtensionPushoutRepresentabilityLocallyFree` for the actual abelian
   scheme.  All investigated contracted-product descriptions meet the same
   missing theorem: effective affine fpqc descent/gluing (or relative Spec)
   over the non-affine abelian base.
2. Target: construct the corresponding pushouts and the natural Ext¹
   classification represented by the scalar extension of the internally
   chosen finite free source module.
3. Prove the single universal-class equality.  This is the precise remaining
   Messing/coherent-cohomology base-change theorem; full naturality for every
   endomorphism is no longer consumed.

Failed approaches and Lean facts worth remembering:

1. `IsVectorGroup` is a proposition with an existentially quantified type.
   A data-valued noncomputable definition cannot eliminate that `Exists`
   directly because of large elimination; use `Classical.choose` and
   `Classical.choose_spec` to select the rank and group-scheme isomorphism.
2. Descent along a base isomorphism is not supplied automatically for the
   custom group-scheme carrier.  The successful proof composes the inverse
   pullback projection with the local isomorphism and affine-space map, then
   proves the product comparison by cancellation against the pullback
   projection.  Reuse this theorem rather than rebuilding a general
   change-of-base framework.
3. The local closed-point argument must not be generalized to arbitrary
   bases: `LocallyFreeVectorGroupsAreFree S` is false there.  It works here
   precisely because the actual Target-M base is the spectrum of a local ring.
4. R6's QC/QS clauses are not an independent easy Lean task.  The current
   generic Shimura carrier has no geometric finiteness fields, so deriving
   them without the genuine source morphism would require adding assumptions
   and would not advance Target M.
5. The contracted-product pushout route remains at the already recorded
   non-affine effective-descent boundary.  Do not let further equivalent
   representations monopolize the project unless the missing gluing theorem
   itself is being formalized.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`, beginning with the genuine source theorem
`D.TargetGenericFunctoriality`.  R6 remains globally highest leverage because
it removes the literal `TargetMSpine` premise.  This invocation closed the
strongest executable internal R3 assumption edge while leaving that global
ordering unchanged.

Exact next mathematical action: enrich the source Shimura construction with
the actual finite-level morphism induced by the carried morphism of Shimura
data and compatible hyperspecial levels, and prove its over-base, QC, and QS
properties to obtain `D.TargetGenericFunctoriality`; then translate the Va3/Va6
theorem selecting the reached open-and-closed normalization component and
transferring pro-etaleness and healthy regularity.  If that absent source
construction continues to make R6 non-executable, the next independent R3
mathematics is the target scalar-extension theorem: construct the target Ext¹
classification and prove that the scalar extension of the actual universal
class is its identity class.  Source contracted-product effectivity is an
alternative only if the missing non-affine fpqc gluing theorem itself is
formalized, not via another adapter or assumption.

Verification passed: direct Lean checks of
`RequestProject/Crystalline/VectorGroupPredicate.lean`,
`RequestProject/Crystalline/AbelianExtVecH1ProjectiveModule.lean`, and
`RequestProject/Vasiu/ActualHodgeMethodI.lean`, followed by
`lake build RequestProject.Crystalline.VectorGroupPredicate
RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.R3Regression
RequestProject.Vasiu.TargetMSpine` (8137 jobs), plus `git diff --check`.
Target M and its required dependency chain are not complete; no indispensable
human input is required; neither completion nor needs-user marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: GST canonical-lift supplier restricted to the actual ordinary family)

This is the newest authoritative checkpoint.  It supersedes older R5 text
which described `canonicalLift_hasCM` and normalization extension as assertions
about every arbitrary Witt-valued point.

Fresh global R1--R7 rescans were performed before selecting work and again
after the R5 production supplier changed.  They were required because the
preceding cycle closed the local universal-kernel/source-Ext representation
edge and this cycle changed a production source interface.

Global frontier rescan:

* R6 remains the only literal `TargetMSpine` premise:
  `Va3Lemma623TransferTheorem D`, beginning with
  `D.TargetGenericFunctoriality`.  `GenericShimuraVariety` still carries only
  an independently selected scheme and structure map.  There is no operation
  induced by the carried morphism of Shimura data, and there are no finite-type
  or separatedness fields from which the required QC/QS instances follow.
  Thus the generic morphism and the subsequent Va3 6.2.3 / Va6 2.4.3
  open-and-closed, pro-etale, and healthy-regular transfer remain genuine
  source mathematics, not an internal Lean proof from the current carrier.
* R2A is connected to production through
  `TargetMAE3QuotientIndexedBridge`.  Its remaining comparison requires the
  actual integral Hodge action into the same lattice `GL`, the rational
  identification with the quotient-indexed AE.3 generic fibre, and
  compatibility of those embeddings.  The present Hodge and AE.3 carriers are
  independent, so this is source-specific comparison mathematics; it does not
  remove the literal R6 premise.
* R3 now has a strong internal local-kernel theorem.  Its remaining source and
  target pushout constructions, target Ext classification, and universal-class
  scalar-extension identity are genuine effective-descent/coherent-cohomology
  boundaries.  The non-affine contracted-product route remains at effective
  affine fpqc descent/gluing and was not reopened.
* R1 remains at the algebraic-group Weil-restriction construction.  R4 remains
  at the classical leaf, product, and central-extension source theorems.  R7
  remains the consumer.
* R5 had a concrete, low-effort, source-faithfulness error on an actual
  production path: its supplier asserted CM and normalization extension for
  every Witt lift, whereas GST only uses the Sh-canonical lift of each ordinary
  point.  This was the strongest executable assumption reduction found by the
  rescan.  It is not globally higher leverage than R6; R6 retains the global
  ordering after the post-change rescan.

Mathematical progress:

* `GSTCanonicalLiftDensityData` now carries an actual family
  `canonicalLift y hy` indexed by ordinary points, together with its reduction
  equation.  The existence form of GST Theorem 1.6.1 is derived as
  `GSTCanonicalLiftDensityData.canonicalLift_exists`; it is no longer an
  independent field.
* `canonicalLift_hasCM` is now indexed by the ordinary point and therefore by
  its actual Sh-canonical lift.  It no longer claims that an arbitrary
  `Open.WittLiftPointData` has CM.  Likewise
  `extension_lies_over_canonical` is required only along this canonical
  ordinary family, which is the family consumed in GST Proposition 8.2.2.
* `canonicalWittLift` and `canonicalNormalizationExtension` are consequently
  maps out of the subtype of ordinary points, not maps out of all Witt lifts.
  `canonicalWittLift_injective` proves that distinct ordinary points have
  distinct canonical lifts: equality of lifts gives equality of their closed
  reduction ideals, and `Ideal.comap_injective_of_surjective` for the special
  fibre quotient recovers equality of the original prime ideals.
* `canonicalNormalizationExtension_injective` then follows by applying the
  lower-Witt-point map and the preceding injectivity theorem.  The pointwise
  normalization witness, the inclusion of the ordinary locus in the Witt
  reduction set, the density theorem
  `GSTCanonicalLiftReductionsDense.of_GST82`, and the production finite-level
  theorem all compile with the narrowed source assumptions.
* `R5Regression` now checks the normalization extension of the actual
  canonical lift at an ordinary point and the resulting injectivity on the
  ordinary locus.  No legacy supplier or adapter was introduced.

Exact R5 production boundary now:

1. Prove GST Theorem 1.6.1 for the actual special fibre: construct the dense
   Sh-ordinary locus and the indexed Sh-canonical Witt lift with its reduction
   equation.
2. Prove GST Theorem 1.6.3(a) for that indexed canonical family, producing the
   CM/special point used by the Mumford--Tate torus step.
3. Construct the GST Lemma 8.2.1 reciprocity lift and the normalization
   extension for those points.  The logical assembly from these facts to dense
   Witt reductions and then to the finite-level kernel is proved.

Failed approaches and Lean facts worth remembering:

1. Do not restore a function
   `Open.WittLiftPointData V A -> GenericSpecialPoint`: it asserts CM for all
   Witt lifts and is substantially stronger than GST Theorem 1.6.3(a).
2. The ordinary-point injectivity proof should contract the two special-fibre
   primes along `Ideal.Quotient.mk` and use
   `Ideal.comap_injective_of_surjective`; elementwise quotient reasoning is
   unnecessary.
3. A direct Lean check of an importer can see a stale `.olean` after changing
   a structure field.  Build `GSTCanonicalLiftDensitySupplier` before checking
   `R5Regression`.
4. Do not manufacture `D.TargetGenericFunctoriality` from the current
   `ModelGeometryBoundary`, and do not reopen the common-base AE.3 pilot,
   ambient global effectivity, or the already-audited contracted-product
   representations.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`, beginning with the actual generic
Shimura-variety morphism `D.TargetGenericFunctoriality`.  This remains globally
highest leverage because it removes the literal premise of `TargetMSpine`.
The R5 branch advanced here was the highest-leverage internally executable
source correction, but it does not displace R6 in the global ordering.

Exact next mathematical action: formalize the finite-level generic
Shimura-variety morphism induced by the carried morphism of Shimura data and
compatible hyperspecial levels, including its over-base, quasi-compact, and
quasi-separated proofs; then translate the Va3/Va6 theorem identifying the
reached open-and-closed component of the target normalization and transferring
pro-etaleness and healthy regularity.  If the absent generic Shimura functor
continues to prevent executable R6 work, the next independent source theorem
is either the R2A common-ambient Hodge action/rational comparison or the R3
target Ext/universal-class scalar-extension theorem; do not continue R5 unless
one of GST Theorems 1.6.1, 1.6.3(a), Lemma 8.2.1, or the actual normalization
extension is being formalized.

Verification passed: direct Lean checking of
`GSTCanonicalLiftDensitySupplier.lean`, followed by
`lake build RequestProject.Conditional.GSTCanonicalLiftDensitySupplier
RequestProject.Vasiu.R5Regression RequestProject.Vasiu.TargetMSpine` (8148
jobs), plus `git diff --check`.  Target M and its required dependency chain are
not complete; no indispensable human input is required; neither completion nor
needs-user marker was created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: R2A common integral `GL` constructed from the good-lattice basis)

This is the newest authoritative checkpoint.  It supersedes older R2A text
which listed construction of an arbitrary Hodge-to-AE.3 common-ambient
morphism as part of the source boundary.

Fresh global R1--R7 rescans were performed both before selecting work and
after closing the R2A common-ambient edge.  The second rescan was required
because the new theorem changes the assumptions of a production handoff into
`TargetMConclusion`.

Global frontier rescan after the change:

* R6 remains globally highest leverage and the only literal
  `TargetMSpine` premise: `Va3Lemma623TransferTheorem D`, beginning with
  `D.TargetGenericFunctoriality`.  The general `GenericShimuraVariety` carrier
  still contains an independently selected scheme and structure morphism, not
  a functorial construction from the carried Shimura datum.  The repository
  constructs the generic morphism and full transfer theorem only for the
  reflexive represented regression case.  It cannot derive the general
  finite-level Shimura morphism or its QC/QS properties from the present
  carrier.
* R2A is connected to production through
  `TargetMAE3QuotientIndexedBridge`.  The formerly arbitrary common integral
  ambient map is now constructed.  The remaining inputs are source-shaped:
  an actual closed action of the Hodge integral model on the actual good
  lattice, an equivalence between AE.3's chosen basis index and the finite
  Hodge-lattice basis, an isomorphism of the AE.3 generic fibre with the
  rational Hodge group, and compatibility of the two rational embeddings.
  These carriers are still independently supplied, so the last items are
  genuine source-specific comparison mathematics.
* R3 remains at the target pushout/Ext-classification and universal-class
  scalar-extension theorem, plus non-affine effective descent for the source
  pushouts.  The local-kernel representation theorem is already closed.
* R1 remains at the algebraic-group Weil-restriction construction.  R4
  remains at the classical leaf/product/central-extension source theorems.
  R5 is at GST Theorems 1.6.1, 1.6.3(a), Lemma 8.2.1, and the canonical
  normalization-extension source inputs.  R7 remains the consumer.
* Thus R6 remains globally highest leverage.  R2A was the highest-leverage
  internally executable branch in this invocation because its missing
  common-ambient step reduced to finite-basis coordinate mathematics.  After
  closing that step, R2A remains a plausible connected frontier but is no
  longer an internal coordinate problem: further progress must prove the
  actual source action/comparison, and should be compared anew with R3 if
  those source objects are still absent.

Mathematical progress:

* `GeneralLinearCoordinate.reindexMatrixUnit` reindexes an actual invertible
  matrix along an equivalence of finite row/column indices.  Determinant
  invariance proves that the resulting matrix remains invertible.
* `coordinateReindexEquiv` constructs the induced algebra equivalence
  `k[GL_n] ≃ k[GL_m]` directly from the universal invertible matrix.  Its
  inverse is the map for the inverse index equivalence; equality is proved on
  the universal coordinate entries.
* `coordinateReindexEquiv_counit` and
  `coordinateReindexEquiv_comul` prove that this algebra equivalence preserves
  the Hopf counit and comultiplication.  The comultiplication proof is the
  actual reindexing of the finite matrix-multiplication sum.  Therefore
  `coordinateReindexBialgEquiv` proves that represented `GL` is independent of
  the names of a finite basis.
* `IntegralQuotientIndexedAE3Data.hodgeLatticeAmbientToIntegralAmbient`
  composes that reindexing equivalence with the proved scalar-extension
  equivalence for represented `GL`.  Given only the source's equivalence
  between `X.G.Index` and the finite basis of the good Hodge lattice, it
  constructs an actual morphism from the lattice `GL` to AE.3's transported
  integral ambient.  The coordinate map is a composite bialgebra equivalence,
  so `hodgeLatticeAmbientToIntegralAmbient_isIsomorphism` proves it is an
  actual affine-group isomorphism.
* `hodgeModelToIntegralAmbientOfLatticeAction` now composes the source's
  integral good-lattice action with this constructed ambient isomorphism.
  Surjectivity of coordinate maps proves automatically that a closed lattice
  action remains a closed immersion in the AE.3 ambient.
* The production theorem
  `quotientIndexed_hodgeLatticeAction_handoff_keeps_target_endpoint` reaches
  `TargetMConclusion I.toSpineInput` and reductivity of the quotient-indexed
  descended group without accepting an arbitrary `hodgeToAmbient` morphism or
  its closed-immersion proof.  It accepts the actual good-lattice action,
  basis-index identification, and rational source comparison; the existing
  uniqueness-of-flat-schematic-closure theorem constructs the integral
  comparison.

Exact R2A production boundary now:

1. Construct the action of
   `I.data.hodgeCover.coverIntegralModel.model` on the actual good lattice as
   a closed immersion into
   `ActualHodgeSiegelCarrier.latticeIntegralLinearAmbient
   I.data.hodgeCover`.
2. Identify the basis of the AE.3 source module `X.G.basis0` with the good
   Hodge-lattice basis, yielding the required finite index equivalence.  No
   additional theorem about the represented `GL` ambient is needed.
3. Identify the generic fibre of the quotient-indexed descended AE.3 group
   with `I.data.hodgeCover.coverGroup` and prove compatibility of this
   isomorphism with the two generic-fibre lattice embeddings.  Flat schematic
   closure then supplies the integral comparison and the production handoff.

Failed approaches and Lean facts worth remembering:

1. Do not define reindexing by manipulating the determinant localization
   directly.  The successful proof evaluates the target coordinate algebra
   on the reindexed universal invertible matrix, uses entry extensionality for
   the inverse equations, and verifies the Hopf laws on entries.
2. `coordinateBaseChangeBialgEquiv` and
   `coordinateReindexBialgEquiv` use explicit Hopf structures on their raw
   coordinate types.  When composing them through a definitionally unfolded
   affine-group base change, install the three local `HopfAlgebra` instances:
   `GL_Index/R`, `GL_Index/ℤ_(p)`, and the Hodge-index `GL/ℤ_(p)`.  Otherwise
   typeclass search reports missing `CoalgebraStruct` even though the affine
   group objects themselves carry the intended structures.
3. After adding a declaration to `GeneralLinearHopf.lean`, a direct Lean check
   of an importer can use a stale `.olean`; build `GeneralLinearHopf` and
   `GeneralLinearBaseChange` first.
4. The current data does not identify the AE.3 source module with the Hodge
   representation and does not give an integral action of the independently
   selected integral model on the lattice.  Do not manufacture either from
   finite-rank equality or from reductivity alone.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`, beginning with the general finite-level
Shimura-variety morphism `D.TargetGenericFunctoriality`; this remains globally
highest leverage because it removes the literal premise of `TargetMSpine`.
The R2A common-ambient coordinate theorem closed here is a real production
assumption reduction, but does not displace R6 in the global ordering.

Exact next mathematical action: enrich the general source Shimura
construction with the morphism induced by the carried map of Shimura data and
compatible hyperspecial levels, prove that it is over the target reflex base
and is quasi-compact and quasi-separated, and then translate the non-reflexive
Va3 6.2.3 / Va6 2.4.3 open-and-closed normalization-component theorem.  If
the required general Shimura functor is still absent, return to R2A only by
constructing the actual integral good-lattice action and the identification
of the AE.3 source basis with that same lattice representation; the ambient
`GL` comparison itself is complete.  The independent fallback is the R3
target Ext classification and universal-class scalar-extension identity.

Verification passed: direct Lean checks of
`RequestProject/Concrete/GeneralLinearHopf.lean` and
`RequestProject/Vasiu/TargetMAE3QuotientIndexedBridge.lean`; then
`lake build RequestProject.Concrete.GeneralLinearHopf
RequestProject.Concrete.GeneralLinearBaseChange
RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge
RequestProject.Vasiu.R2ARegression RequestProject.Vasiu.TargetMSpine` (8150
jobs); plus `git diff --check`.  Target M and its required dependency chain are
not complete; no indispensable human input is required; both marker files
remain absent.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: R3 production consumes representability of the actual base-changed Ext¹ extension)

This is the newest authoritative checkpoint.  It supersedes older R3 text
which described an independently chosen target natural classification and a
separate equality with its universal identity class as the exact production
signature.

A fresh global R1--R7 rescan was performed before selecting work because the
previous invocation closed the R2A common-integral-ambient production edge.

Global frontier comparison:

* R6 remains the globally highest-leverage literal frontier:
  `Va3Lemma623TransferTheorem D`, beginning with
  `D.TargetGenericFunctoriality`.  It is the only direct premise of
  `TargetMSpine`.  The general carrier still chooses its generic
  Shimura-variety scheme and structure map independently and supplies no
  functorial finite-level construction.  Only the represented reflexive
  regression constructs the required generic morphism and full transfer.
  Thus this is a genuine missing source construction, not an internal Lean
  proof available from the current fields.
* R2A remains production-connected through
  `TargetMAE3QuotientIndexedBridge`, but its remaining data are now genuinely
  source-specific: the integral Hodge action on the actual good lattice, the
  identification of that lattice representation with AE.3's source module,
  and the compatible rational generic-fibre comparison.  The independent
  carriers do not determine these facts.
* R3 was the strongest internally executable mathematical edge.  The previous
  signature asked for target pushouts, an arbitrary target natural
  classification, and equality of the actual scalar-extended source class
  with that classification's identity class.  The production route now asks
  directly for target pushouts and the coherent-cohomological theorem that
  the *actual scalar-extended source universal extension* represents target
  `Ext¹`.  Source pushouts remain needed to construct the finite free
  relative-`H¹` datum.  Actual contracted-product quotient effectivity and
  coherent `R¹f_* O_A` base change are genuine source boundaries.
* R1 remains at the nontrivial algebraic-group Weil restriction.  R4 remains
  at the classical leaf/product/central-extension theorems.  R5 remains at
  GST Theorems 1.6.1 and 1.6.3(a), Lemma 8.2.1, and the actual normalization
  extension.  R7 remains the final consumer.

Mathematical progress:

* `extVecRepresentationLocallyFree_universalExtensionBaseChange_of_extClass_eq`
  proves that equality of the actual scalar-extended identity class with a
  target universal class transports the entire target representability
  theorem.  The proof rewrites the fixed class in every classifying map
  `Hom(K,V) -> Ext(A,V)`; it does not choose an isomorphism of total spaces or
  invoke universality as an intermediate step.
* `isUniversal_universalExtensionBaseChange_of_extClass_eq` now factors
  through that representability theorem.  This records the correct
  mathematical dependency: coherent class comparison first identifies the
  actual representing extension, and representability plus the already-proved
  abelian-to-vector Hom vanishing gives Messing universality.
* `abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation`
  constructs the target UVE witness directly from representability of the
  actual base-changed extension.
* `universalVectorExtensionBaseChange_of_targetExtRepresentation` derives the
  UVE comparison from this source-native target theorem.
* `ActualHodgeMethodICarrier.dMessing_baseChange_of_h1ProjectiveRepresentation`
  connects that result to the actual Hodge carrier, and
  `dMessing_baseChange_of_localKernelRepresentation` constructs the source
  finite free relative-`H¹` datum from source pushouts.  Its target
  cohomological input is now one actual representability statement; neither a
  caller-selected target universal class nor a separate identity-class
  equation appears in the production endpoint.

Exact R3 production boundary now:

1. Construct contracted-product quotients for locally free vector extensions
   over the source and target bases, yielding
   `VectorExtensionPushoutRepresentabilityLocallyFree` on both sides.  The
   quotient laws and universal property after the quotient exists are proved;
   the remaining step is effective fpqc object descent, not the already-closed
   smoothness or morphism-descent theorem.
2. Prove coherent proper base change in the exact represented form
   `ExtVecRepresentationLocallyFree H'
   (D.universalExtensionByBaseChangedK)`: pushing the actual scalar extension
   of the source universal extension along every map from its base-changed
   finite-projective kernel must classify every target vector extension
   uniquely.
3. With those two source theorems, target UVE existence, UVE base change, and
   the `D_Messing` linear equivalence are now theorems.

Failed approaches and Lean facts worth remembering:

1. Do not recover the target theorem by choosing an arbitrary target
   classification and then carrying an extra identity-class equality through
   production.  The source theorem is representability of the actual
   base-changed extension itself.  When a class equality is available, direct
   rewriting of `extVecMapLF` transports bijectivity.
2. Finite projectivity of the kernel and the tensor-product vector-group
   comparison do not prove target Ext representability.  That step is the
   substantive coherent `R¹f_* O_A` base-change theorem.
3. `FppfMorphismDescent` descends morphisms after an object exists; it does not
   construct the contracted-product quotient object.  Do not confuse this
   remaining effective object-descent theorem with the closed smooth-fppf
   descent edge.
4. After changing `AbelianExtVecH1ProjectiveModule.lean`, a direct check of an
   importer can see a stale `.olean`.  Build that module before checking
   `ActualHodgeMethodI`.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D`, beginning with the general finite-level
Shimura-variety morphism `D.TargetGenericFunctoriality`.  This remains globally
highest leverage because it removes the literal `TargetMSpine` premise.  The
R3 branch was the highest-leverage internally executable branch in this
invocation, but after the representability signature was connected to the
actual Hodge carrier it reaches genuine coherent-cohomology and effective
object-descent source boundaries and does not displace R6 globally.

Exact next mathematical action: formalize the general finite-level generic
Shimura-variety morphism induced by the carried morphism of Shimura data and
compatible hyperspecial levels, including its over-reflex-base, quasi-compact,
and quasi-separated properties, and then translate the Va3 6.2.3 / Va6 2.4.3
normalization-component transfer.  If the general Shimura functor remains
absent from the carrier, the next R3 source action is to translate coherent
proper base change directly as representability of
`D.universalExtensionByBaseChangedK`; do not reintroduce a free-standing
target identity class.  The independent connected alternative is the R2A
actual good-lattice action and compatible rational source comparison.

Verification passed: direct Lean checking of
`RequestProject/Crystalline/AbelianExtVecH1ProjectiveModule.lean` and
`RequestProject/Vasiu/ActualHodgeMethodI.lean`; then
`lake build RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
RequestProject.Vasiu.ActualHodgeMethodI RequestProject.Vasiu.R3Regression
RequestProject.Vasiu.TargetMSpine` (8137 jobs); plus `git diff --check`.
Target M and its dependency chain are not complete.  No indispensable human
input is required, and both marker files remain absent.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: R6 closed-component clause is a theorem, not a Va3 source output)

This is the newest authoritative checkpoint.  It supersedes older R6 text
which listed both openness and closedness of the selected component immersion
as independent outputs of `Va3Lemma623TransferTheorem.apply_theorem`.

A fresh global R1--R7 rescan was performed before selecting work because the
previous invocation reached genuine R3 coherent-cohomology and effective
object-descent boundaries.

Global frontier comparison:

* R6 remains the globally highest-leverage branch because
  `Va3Lemma623TransferTheorem D` is the sole literal mathematical premise in
  `TargetMSpine`.  Its general `GenericShimuraVariety` objects are still
  independently selected, so the finite-level morphism
  `D.TargetGenericFunctoriality` cannot be manufactured from the current
  carrier.  The non-reflexive derived-isogeny/component comparison is also a
  genuine Va3 6.2.3 / Va6 2.4.3 source theorem.
* R2A remains connected through `TargetMAE3QuotientIndexedBridge`, but the
  actual integral good-lattice action, AE.3 source-module identification, and
  compatible rational comparison are absent source-specific objects.
* R3 now ends at effective contracted-product quotient objects and coherent
  proper base change for the actual Ext¹-representing extension.  Neither is a
  consequence of its present scheme and module interfaces.
* R1 remains at the nontrivial algebraic-group Weil restriction; R4 at the
  classical leaf/product/central-descent theorems; R5 at the actual GST
  ordinary canonical-lift, CM, reciprocity, and normalization-lift theorems;
  R7 is the consumer.  None offered a shorter executable path to the literal
  endpoint than the R6 closed-component dependency identified below.

Target mathematical claim, source support, and proof:

1. The Target-M conclusion needs the selected component map
   `i : U ⟶ M_{O_(v₂)}` to be both open and closed.
2. The existing source output already gives that `i` is open, that
   `n : M₂ ⟶ U` is a Vasiu pro-étale cover and hence surjective, and that
   `n ≫ i` is the constructed normalization morphism.  The constructed
   normalization morphism is proved integral.
3. Previously `Va3Lemma623TransferTheorem.apply_theorem` nevertheless required
   `IsClosedImmersion i` as an independent output.
4. The exact missing lemma was: if `n` is surjective, `i` is an open
   immersion, and `n ≫ i` is integral, then `i` is a closed immersion.
5. `isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral`
   proves it.  Integrality makes the composite universally closed;
   `UniversallyClosed.of_comp_surjective` descends universal closedness to
   `i`; an open immersion is a preimmersion; and its now-closed range upgrades
   it to a closed immersion.

Mathematical and production progress:

* The general scheme lemma above is now proved in
  `CorrectedPreabelianTransferSourceData.lean`.
* `Va3Lemma623TransferTheorem.apply_theorem` no longer contains
  `IsClosedImmersion i`.  Its remaining geometric output is an open component,
  a pro-étale normalization cover, the factorization through the constructed
  normalization morphism, and the target integral-canonical-model theorem.
* `gst_8_2_4_preabelian_transfer` rewrites the factorization to obtain
  integrality of `n ≫ i`, obtains surjectivity from the concrete pro-étale
  cover, proves closedness by the new lemma, and still produces the unchanged
  `TargetMConclusion`.
* The fully proved reflexive represented Va3 instance was updated to the
  smaller source signature.  Thus this is an actual assumption removal on the
  direct `CorrectedPreabelianTransferSourceData -> TargetMSpine` production
  path, not a parallel wrapper.

Failed approaches and facts worth remembering:

1. Do not retain closedness in the Va3 source theorem.  It follows from the
   other actual outputs and the already-constructed relative normalization.
2. No flatness or quasi-compactness theorem for the inverse-limit pro-étale
   cover is needed.  Only its already-proved surjectivity is used.
3. Do not attempt a separate ring-theoretic proof that an integral open
   immersion is closed.  Universal closedness cancels directly across the
   surjective precomposition, and `IsClosedImmersion.of_isPreimmersion`
   finishes from the closed range.
4. A direct importer check after changing the transfer structure can use a
   stale `.olean`; build `CorrectedPreabelianTransferSourceData` before its
   `TargetMSpine` consumers.

Exact current production frontier: construct
`Va3Lemma623TransferTheorem D` with its reduced source content.  First
construct the actual finite-level Shimura-variety morphism
`D.TargetGenericFunctoriality`.  Then translate the non-reflexive Va3 6.2.3 /
Va6 2.4.3 derived-isogeny argument giving an open component `U`, a pro-étale
map from the constructed target normalization to `U`, its factorization over
`M_{O_(v₂)}`, and the target integral-canonical-model theorem.  Closedness
of `U` is no longer part of this frontier.  R6 remains globally highest
leverage after this change because completing these remaining source claims
removes the literal premise of `TargetMSpine`.

Exact next mathematical action: formalize generic Shimura functoriality for
the carried morphism `D.targetToBase` and compatible hyperspecial levels,
including the actual map over `D.genericBaseMap` and its finite-level QC/QS
properties.  Once that source construction is available, formalize the
strict-henselian connected-component comparison under
`D.coverDerivedIdentification` and `D.derivedIsogeny`, proving the remaining
open/pro-étale/factorization/ICM output without reintroducing closedness.  If
the generic Shimura functor remains absent as a major theory boundary, the
next independent connected action is the R2A actual good-lattice action and
rational comparison, not further R6 carrier reshaping.

Verification passed: direct Lean checking of
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`, then
`lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.TargetMSpine
RequestProject.Vasiu.R7Regression` (8068 jobs), plus `git diff --check`.
Target M and its required dependency chain are not complete.  No
indispensable human input is required, and both marker files remain absent.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: R6 generic QC/QS obligations derived from source pro-finiteness)

This is the newest authoritative checkpoint.  It supersedes older R6 text
which listed quasi-compactness and quasi-separatedness as independent parts of
`D.TargetGenericFunctoriality`.

A fresh global R1--R7 rescan was performed because the preceding invocation
removed the closed-component clause from the direct R6 production theorem.

Global frontier comparison:

* R6 remains globally highest leverage because
  `Va3Lemma623TransferTheorem D` is the sole literal mathematical premise of
  `TargetMSpine`.  The direct first edge is the generic Shimura morphism for
  `D.targetToBase` and the compatible hyperspecial levels.  The general
  `GenericShimuraVariety` carrier still selects its scheme independently and
  has no Shimura functor, so the underlying morphism cannot be constructed
  from the existing fields.
* R2A remains production-connected through
  `TargetMAE3QuotientIndexedBridge`, but a direct inspection confirmed that
  `GoodLatticeSourceContext` records only an injective homomorphism on rational
  points.  The independently selected `IntegralModelAtP.model` has no action
  on that lattice, and the quotient-indexed AE.3 datum has no relation to the
  Hodge group.  Thus the remaining integral action, source-module
  identification, and rational generic comparison are genuine source data,
  not consequences of the current structures.
* R3 remains at effective contracted-product quotient objects and coherent
  proper base change for the actual scalar-extended Ext1-representing
  extension.  R1 remains at nontrivial algebraic-group Weil restriction; R4
  at the classical leaf/product/central-extension theorems; R5 at the GST
  ordinary/CM/reciprocity/normalization-lift source theorems; R7 is the
  consumer.  None currently has a shorter literal route to `TargetMSpine`.

Source rescan and exact mathematical translation:

* The repository source `Va3_src/Va3_2003.tex`, Lemma 6.2.3, was checked
  directly.  Its proof first replaces the comparison by a finite map of
  Shimura triples, identifies the relevant generic Shimura variety with an
  open-and-closed subscheme, and in the reverse direction constructs the
  target component by effective Galois descent.  Its final assertion is an
  isomorphism of connected components after strict henselization.  GST 8.2.4
  applies that proof to quadruples at `v_2`.
* Consequently the actual unresolved component theorem needs a finite map of
  Shimura data/same-adjoint-quadruple relationship and strict-henselian
  component descent.  The present carrier contains group morphisms and
  derived-group comparisons, but no datum-side map relation, no functorial
  Shimura construction indexed by that relation, and no strict-henselian
  component carrier.  The general Va3 conclusion therefore cannot be derived
  from the present fields.
* The same source passage states that the functorial generic Shimura morphism
  is pro-finite.  At the scheme level needed by the repository, its useful
  consequence is integrality.  An integral morphism is affine and hence
  quasi-compact; it is also separated and hence quasi-separated.

Mathematical and production progress:

* `GenericShimuraBaseChangeMap` now carries
  `IsIntegralHom hom`, the source-faithful consequence of pro-finiteness,
  instead of caller-supplied `QuasiCompact hom` and `QuasiSeparated hom`
  fields.
* `GenericShimuraBaseChangeMap.quasiCompact` derives quasi-compactness through
  the affine-morphism theorem, and
  `GenericShimuraBaseChangeMap.quasiSeparated` derives separatedness from
  affineness and then quasi-separatedness.  Both are installed as instances,
  so the existing relative-normalization construction consumes them without
  any new adapter.
* The represented reflexive generic functoriality proof now supplies only the
  integral property of its isomorphism; its QC/QS obligations disappear.
  `targetGenericToBaseChange`, the constructed target normalization, the
  reduced Va3 transfer theorem, and the unchanged `TargetMConclusion` all
  compile through this smaller and source-shaped interface.

Failed approaches and facts worth remembering:

1. Do not try to manufacture the R2A integral lattice action from the
   pointwise rational symplectic embedding.  A homomorphism on rational points
   does not determine a morphism of the independently chosen integral group
   model.
2. Do not reintroduce QC and QS as source fields for the R6 generic morphism.
   Once the source's pro-finite map is translated as an integral scheme
   morphism, both properties are theorems.
3. The exact Va3 6.2.3 proof is not merely a statement about two abstract
   derived groups.  It uses a finite map of Shimura data, the same adjoint
   quadruple, generic connected components, strict henselization, and
   effective Galois descent.  Further R6 carrier reshaping that does not add or
   construct these mathematical relationships will not prove the theorem.
4. Integrality of the generic Shimura morphism is distinct from integrality of
   the generic-to-integral-model composite: the latter also passes through the
   generic-fibre inclusion and should not be asserted integral.

Exact current production frontier: construct the actual generic Shimura
morphism induced by `D.targetToBase` and level compatibility and prove the
source's pro-finite/integral assertion.  Quasi-compactness and
quasi-separatedness are no longer part of that frontier.  Then translate the
Va3 6.2.3 / GST 8.2.4 finite-map and strict-henselian connected-component
comparison, yielding the remaining open-component, pro-etale factorization,
and target-ICM clauses.  Closedness remains an internal theorem from the
previous checkpoint.

Exact next mathematical action: if a source-level Shimura functor/map carrier
is added or found, construct `D.TargetGenericFunctoriality` from its actual
pro-finite morphism using the new integral interface, and then formalize the
strict-henselian component isomorphism plus effective descent used in Va3
6.2.3.  If those source objects remain absent, perform the required global
rescan and prefer the independent R3 contracted-product effectivity or
coherent proper-base-change theorem over adding another assumption-shaped R6
adapter.  R6 remains globally highest leverage by its literal dependency path,
but it is now at a genuine source-construction boundary rather than a QC/QS
Lean-engineering problem.

Verification passed: direct Lean checking of
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`, then
`lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.TargetMSpine
RequestProject.Vasiu.R7Regression` (8068 jobs).  Target M and its required
dependency chain are not complete.  No indispensable human input is required;
neither marker file should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 §2.4 finite quadruple map now constructs GST generic functoriality)

This cycle followed Va3 §2.4, Va3 Lemma 6.2.3 (lines 4705--4714), and GST
§8.2.4 linearly.  It supersedes the preceding R6 statement that
`D.TargetGenericFunctoriality` was still an independently supplied field of
`Va3Lemma623TransferTheorem`.

Mathematical/source progress:

* `ShimuraDatumBoundary.MapsDatum` and `ShimuraPairMap` now represent the
  source definition of an actual map `(G₁,X₁) → (G₂,X₂)`: an actual represented
  group morphism taking the source datum into the target datum.  The Hodge
  cover and GST target-to-base maps now carry this exact datum relation.
* `FiniteShimuraTripleMap` and `FiniteShimuraQuadrupleMap` carry actual Shimura
  pairs, hyperspecial levels, derived closed subgroups, the actual induced
  derived morphism, its commuting square with the group morphism, its actual
  central-isogeny property, the reflex-field inclusion, and primes lying over
  one another.  This is Va3 §2.4's definition of a finite map; it contains no
  generic scheme or transfer conclusion.
* `CorrectedPreabelianTransferData.targetToBaseFiniteMap` constructs the GST
  §8.2.4 finite quadruple map from the corrected source data.  In particular,
  `D.derivedIsogeny` can no longer be unrelated to `D.targetToBase`.
* `ModelGeometryBoundary.finiteMapFunctoriality` is the deliberately external,
  actual-object-indexed canonical-Shimura theorem: `[De2, Cor. 5.4]` supplies
  functoriality and Va3 §2.4 supplies pro-finiteness, retained at scheme level
  as integrality.  QC and QS remain derived from integrality.
* `D.targetGenericFunctoriality` is constructed from `D.targetToBaseFiniteMap`.
  `Va3Lemma623TransferTheorem` no longer contains a `genericFunctoriality`
  field.  Its sole remaining content is the strict-henselian
  component/descent transfer conclusion.

Exact first missing source step: formalize the strict-henselian connected
components in Va3 Lemma 6.2.3, the isomorphism of the relevant components
induced by the finite/same-derived comparison, and the effective Galois
descent used at Va3 line 4712 (citing `[Mu1, p. 112]` at the exact effectiveness
boundary).  Then construct the descended open component and transfer EP/ICM.

Verification passed: direct Lean checks of
`CorrectedHodgeCoverSourceData.lean`,
`CorrectedPreabelianTransferSourceData.lean`, and `R6Regression.lean`; then
`lake build RequestProject.Conditional.CorrectedHodgeCoverSourceData
RequestProject.Conditional.CorrectedPreabelianTransferSourceData
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.R6ProEtaleRegression
RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R7Regression` (8152
jobs).  The relevant axiom print reports only `propext`, `Classical.choice`,
and `Quot.sound`; no `sorry`, `admit`, or custom axiom was added.

Failed Lean approaches worth retaining: rewriting the opaque
`TargetGenericFunctoriality` abbreviation does not expose its base map; first
`change` to the explicit `GenericShimuraBaseChangeMap`.  The coordinate algebra
of the represented whole closed subgroup is not a `Subsingleton`; prove the
derived square by affine-group-hom extensionality and reduce coordinates using
surjectivity of `ℚ → O(G)`.

General Target M remains open, no indispensable user artifact is missing, and
neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 strict-henselian component objects constructed)

This cycle followed Va3 Lemma 6.2.3, especially the reflex-prime etaleness,
common strict-henselization, and final connected-component clauses at Va3
lines 4707--4714, together with GST section 8.2.4.  It supersedes the preceding
statement that strict-henselian connected-component objects were absent.

Mathematical/source progress:

* `Va3CommonStrictHenselization D` now carries the actual single ring
  `O_(v2)^sh = O_(v1)^sh`, actual arithmetic maps from both local reflex
  rings, actual henselianity and separably closed residue field, cartesian
  generic squares, and the exact healthy-test-class base-change theorems.  Its
  source leg is constructed as the composite through `O_(v2)`; the integral
  and generic composition equalities are proved by construction.
* The source Hodge-cover model and the already constructed target
  normalization are now actual models over that same strict base.  The source
  model is proved smooth and its concrete ICM witness is proved to base change
  to the common strict henselization.
* `SchemeConnectedComponent X` is not an arbitrary clopen witness: it is an
  actual open-and-closed immersion whose range equals the genuine topological
  connected component of the image of an actual point.  Its range is proved
  connected and clopen.  `SchemeConnectedComponentIsoOver` carries an actual
  base-linear scheme isomorphism, and symmetry is proved.
* `Va3StrictHenselianComponentComparison D H g` now states the exact actual
  comparison object used in the last sentence of Va3 Lemma 6.2.3, between a
  genuine component of the base-changed source model and a genuine component
  of the base-changed constructed target normalization.  It is a target for
  the next Vasiu deduction and has not been inserted as a field of
  `Va3Lemma623TransferTheorem`.

Deliberately external cited theorems:

* Etaleness of the actual reflex-prime map is isolated at Va3's exact citation
  `[Mi3, 4.7]`: J. S. Milne, *Shimura Varieties and Motives*, Proc. Symp.
  Pure Math. 55 (1994), Part 2, Section 4.7.
* Existence and the standard cartesian/healthy-base-change properties of the
  common strict henselization remain the narrow external algebraic-geometry
  boundary (EGA IV, Section 18.8, together with Va3 3.2.2(4) and 3.2.3.3 for
  healthy-regular tests).  This boundary contains
  no component comparison, descent datum, open component, pro-etale
  factorization, EP transfer, or target-ICM conclusion.

Exact first missing source step: construct
`Va3StrictHenselianComponentComparison D H
(D.targetGenericToBaseChange D.targetGenericFunctoriality)` from the actual
finite/same-adjoint-derived comparison and the Galois descent datum in Va3
line 4712.  The effectiveness theorem retained from `[Mu1, p. 112]`
(D. Mumford, *Abelian Varieties*, Tata Institute / Oxford University Press,
1988) must be
indexed by the actual finite Galois base extension, actual action/cocycle, and
actual component scheme, and may output only the descended component and its
base-change isomorphism.  It must not assume the open component or target ICM.

Verification passed: direct Lean checking and `lake build` of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData` and
`RequestProject.Vasiu.R6Regression`; then `lake build
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.R6ProEtaleRegression
RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R7Regression` (8152
jobs), plus `git diff --check`.  The focused axiom print for the new strict
base-change ICM theorem and component-isomorphism symmetry reports only
`propext`, `Classical.choice`, and `Quot.sound`; the changed Lean files contain
no `sorry`, `admit`, `sorryAx`, or custom axiom.

Failed Lean/source approaches worth retaining:

1. `IsConnected` is ambiguous after opening `CategoryTheory`; use
   `_root_.IsConnected` for the topological component range.
2. `over` is a Lean parser keyword and cannot be used as a structure field;
   the base-linearity equation is named `commutes`.
3. Reversing a component isomorphism requires first changing
   `e.iso.symm.hom` to `e.iso.inv`, then reassociating before using the original
   comparison equation.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-25, newest authoritative: descended component finite/integral and canonical normalization comparison constructed)

This cycle began with a whole-project rescan of the directives, persistent
state, recent Git history, Target-M spine, R6 production development, pinned
Mathlib normalization/descent APIs, and the exact text of Va3 Lemma 6.2.3
(source lines 4705--4714). The highest-leverage unresolved statement was the
integrality of the actual descended component map
`Q.descendedToAmbient I A K`; without it, Mathlib's relative-normalization
universal property could not even produce the comparison map to `C_p`.

Mathematical progress made:

* The component-induction layer now constructs the coproduct of the ambient
  Hecke translates of `C_p`, proves smoothness of its structure morphism, and
  identifies its generic fibre with the full target Shimura variety using the
  actual disjoint orbit-component cover from Va3 3.3.2.
* The source-component map to the ambient target-prime model is factored
  through the actual base-changed source normalization. Its scalar extension
  is proved integral from the closed component inclusion and the integral
  normalization morphism.
* `descendedToAmbient_universallyClosed` descends universal closedness from
  that integral scalar extension along the finite etale fpqc target cover.
* `descendedToAmbient_locallyOfFiniteType` cancels the ambient structure map
  from the smooth structure morphism of `C_p`.
* `descendedToAmbient_separated` descends universal closedness of the
  diagonal and upgrades the universally closed immersion to a closed
  immersion.
* `descendedToAmbient_locallyQuasiFinite` proves finite fibres downstairs.
  For a target point, it chooses a point above it in the finite etale cover,
  uses the cartesian base-change square and
  `Scheme.Pullback.exists_preimage_pullback` to map the finite upstairs fibre
  surjectively onto the downstairs fibre, and invokes Mathlib's finite-fibre
  criterion.
* Properness plus local quasi-finiteness now proves
  `descendedToAmbient_isFinite`; consequently
  `descendedToAmbient_integral` is a theorem, not a field of the Mumford
  effectivity output.
* `descendedGenericComponentNormalizationData` defines the actual relative
  normalization datum for the selected target generic component.
  `normalizationToDescendedComponent` is the canonical map from that
  normalization to `C_p`, constructed by the universal property using the
  new integrality theorem. Its ambient factorization and its restriction to
  the generic component are proved by
  `normalizationToDescendedComponent_toAmbient` and
  `toNormalization_normalizationToDescendedComponent`.

Exact current theorem/frontier: the canonical comparison

```
normalizationToDescendedComponent :
  normalization(ambient model in the selected generic component) -> C_p
```

now exists and is integral, lies over the ambient target-prime model, and is
the identity comparison on the displayed generic fibre. The next missing
mathematical statement is that this comparison is an isomorphism. The
shortest proof avoids adding a normality assumption: first prove that a
smooth `O_(v2)`-scheme is its own relative normalization in its generic fibre
by applying Mathlib's `normalization_smoothBaseChange` to the normalization
of `Spec O_(v2)` in its fraction field (the local reflex ring is already an
integrally closed domain). Then prove normalization transitivity across the
integral map `C_p -> M_{O_(v2)}` using the two normalization universal
properties. Their composite identifies the displayed comparison as an
isomorphism.

Failed approaches worth retaining:

* Pinned Mathlib explicitly lacks direct fpqc descent of `IsAffineHom`, so
  trying to obtain integrality by descending affineness cannot close this
  edge. The successful replacement is universal closedness + finite type +
  separatedness + finite fibres, followed by proper plus quasi-finite.
* `IsAffineHom.of_comp` cancels a target-side composite; it cannot infer
  affineness of a morphism from an affine surjective precomposition.
* Scheme pullback points are not plain pairs of points: residue-field tensor
  products carry an additional prime. The finite-fibre proof must use
  `hpb.flip.isoPullback` and `Scheme.Pullback.exists_preimage_pullback`, not a
  projected point-pair construction.
* The normalization of the full target generic object cannot be compared
  directly with one selected component. The comparison must first be made
  componentwise and only then assembled through the proved Hecke component
  induction.
* A new caller-supplied normality or normalization field is unnecessary.
  Smooth base change of the already proved affine normalization of the DVR
  generic point supplies the normality calculation in the exact form needed.

Verification at this checkpoint: the direct Lean check of
`CorrectedPreabelianTransferSourceData.lean`, including the finite/integral
descent block and canonical normalization comparison, passed. Output contains
only the existing lint warnings and the standard `propext`,
`Classical.choice`, and `Quot.sound` axiom set. Downstream Target-M and R6
checks should be rerun after the source module is built.

Exact next mathematical action: finish the smooth-base-change proof that
`ICMGeometry.genericFibreProj Q.descendedComponent.structureMorphism` has
identity relative normalization, prove normalization transitivity across
`Q.descendedToAmbient`, and deduce `IsIso
Q.normalizationToDescendedComponent`. Then assemble these component
normalization isomorphisms across `OrbitComponent`, identify the full
component-induced model with `D.targetNormalizationModel`, and use the
compact quotient to construct `Va3Lemma623TransferTheorem`.

General Target M remains open. No indispensable user artifact is missing,
and neither stop marker should be created.

Invocation checkpoint - Target M continuation (2026-08-25, newest authoritative: Va3 3.3.2 stabilizer action and compact quotient reached)

Highest-leverage edge selected: complete the component criterion invoked in
the first paragraph of the proof of Va3 Lemma 6.2.3 after the descended
component `C_p` acquired smoothness and EP.  The source says that the
prime-to-`p` stabilizer `𝒽` must act naturally and continuously on `C_p`
and that, for a compact open `𝒽₀`, the map
`C_p -> C_p/𝒽₀` is a pro-etale cover with smooth quasi-compact
quotient.

Mathematical progress made:

* `Va3TargetComponentStabilizerData` now carries the actual totally
  disconnected locally compact ambient finite-adelic group, its actual
  natural Hecke action on the target generic Shimura variety, the actual open
  component stabilizer subgroup, the restricted action on the selected
  component, the restriction compatibility equation, an actual compact open
  subgroup, and Va3 Lemma 3.3.2 transitivity on represented connected
  components.  It contains no integral action, quotient, normalization, or
  ICM conclusion.
* `Va3TargetComponentStabilizerData.exists_translate_point` proves the
  pointwise orbit-cover statement: every point of the target generic Shimura
  variety lies in an ambient Hecke translate of the selected component.  This
  is the concrete component-cover consequence needed for global
  reconstruction.
* `ICMGeometry.extendGenericAction` proves the general EP mathematics used
  implicitly in Va3 3.2.3(1): on a smooth model with EP, every generic Hecke
  action extends uniquely to the integral model.  The neutral and
  multiplication laws are proved by EP uniqueness, and inverses are the
  extensions of inverse generic elements.  `extendGenericAction_generic`
  proves that the resulting integral action has exactly the prescribed
  generic restriction.
* `descendedGenericStabilizerAction` transports the natural selected-component
  action across the proved generic comparison, and
  `descendedStabilizerAction` applies the preceding theorem to construct the
  actual `𝒽`-action on `C_p`.  Its generic compatibility is proved as
  `descendedStabilizerAction_generic`; no integral action law is supplied by
  a caller.
* `Va3TargetComponentCompactQuotientData` types the remaining canonical
  continuity input as actual objects: an actual categorical quotient by
  `𝒽₀`, an actual cofiltered finite-etale tower and actual limit
  realization of the quotient projection, and smooth/local-finite-type/
  quasi-compact properties on the actual quotient structure morphism.
  `projection_proEtale`, `projection_surjective`, and `projection_over` are
  derived theorems.

Exact current theorem/frontier: all local component hypotheses in the
"it is enough to show" sentence of Va3 6.2.3 are now represented on actual
schemes and morphisms: the generic fibre is the selected target component,
`C_p` is smooth and has EP, the natural stabilizer action is constructed, and
the compact quotient is smooth quasi-compact with `C_p` an actual Vasiu
pro-etale cover.  The first unresolved statement preventing Target M is now
the Va3 3.3.2 component-induction/reconstruction theorem: assemble the
ambient Hecke translates of `C_p` (using the proved orbit cover) into a model
whose generic fibre is the full target Shimura variety, and prove smoothness,
surjectivity, and EP componentwise.  Then identify that reconstructed model
with the already constructed relative normalization/open-and-closed target
locus required by `Va3Lemma623TransferTheorem`.

Failed approaches worth retaining:

* `Va3GenericComponentComparison.transportAction` was artificially restricted
  to a universe-zero group, so it could not transport the finite-adelic
  stabilizer living in universe `v`.  Generalizing its group parameter to an
  independent universe resolved the genuine type mismatch; no mathematical
  assumption changed.
* A stabilizer represented only as an isolated topological group is
  insufficient for global reconstruction.  It must be an actual subgroup of
  the ambient finite-adelic group, with an ambient action and Va3 3.3.2
  transitivity.  Those relations are now explicit.
* `FiniteLevelSystem` alone does not prove a model is the inverse limit of its
  finite levels.  The pro-etale statement therefore uses an actual
  `VasiuProEtaleCoverData` tower and limit realization rather than a bare
  pro-etale proposition or an unjustified inference from quotient existence.

Verification passed: repeated direct Lean checks while constructing the
action and quotient, followed by a successful targeted `lake build` of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData` (8072
jobs).  Output contains only the pre-existing `simp` lint warnings and the
standard `propext`, `Classical.choice`, and `Quot.sound` axiom set.

Exact next mathematical action: construct the scheme coproduct indexed by
the distinct ambient Hecke translates of the selected component, prove its
generic-fibre map to the target Shimura variety is an isomorphism using
`exists_translate_point` and disjointness of connected components, and
assemble the componentwise smooth/EP data into the full target integral
canonical model.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 descended generic-to-ambient compatibility)

This cycle followed the reverse implication of Va3 Lemma 6.2.3 at line 4712,
where the extension of the natural Shimura morphism identifies selected
connected components before Mumford effectivity, and GST §8.2.4 lines
2893--2897.

Mathematical statement actually proved:
`BaseChangeCompatibility.targetAmbientMap_eq` records only the source's
canonical generic restriction equation on the actual component and actual
morphism `C''_p → M_{O_(v₂)}`.  From it,
`descendedTargetGenericComparison_toAmbient` proves through the actual finite
Galois fpqc quotient that the descended generic-component isomorphism,
followed by the actual target generic morphism, equals the generic fibre of
`descendedToAmbient`.  No normalization, open component, EP, or ICM
conclusion is assumed.

Deliberately external cited theorems are unchanged: the canonical component
relation remains in the Va3 3.2.14--3.2.15 boundary, the `Z_(p)` form of
Deligne `[De1, 1.15]`; effective component existence remains exactly Mumford,
*Abelian Varieties*, Ch. III, §12, Thm. 1, pp. 111--112 (`[Mu1, p. 112]`).

Exact first missing source step: prove that `descendedToAmbient` is the
normalization of the actual ambient model in
`C.targetComponentOverBase`; then identify it with the corresponding open
component of the full constructed target normalization before forming the
strict-henselian connected-component comparison.

Verification passed: fresh
`lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData`;
`lake env lean RequestProject/Vasiu/R6Regression.lean`; both axiom reports
list only `propext`, `Classical.choice`, and `Quot.sound`; and `git diff
--check` passes.

Failed Lean approach worth retaining: direct `rw` with the three-arrow
component equation failed under reassociation when a further ambient
morphism was present.  Postcomposing the equation with `congrArg` produced
the stable categorical rewrite used in the final proof.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 finite Galois component-descent boundary)

This cycle followed the reverse implication of Va3 Lemma 6.2.3, especially
line 4712, and checked Mumford, *Abelian Varieties*, Chapter III, Section 12,
Theorem 1, pp. 111--112 (`[Mu1, p. 112]` in Va3).

Mathematical/source progress:

* `Va3FiniteGaloisBase O` now carries the actual selected finite etale
  surjective Galois base cover, an actual finite group acting faithfully by
  base automorphisms, and the actual categorical quotient property.
* The source and already constructed target-normalization models are actually
  base changed to that cover; source smoothness is proved by base change.
* `Va3GaloisComponentDescentDatum D E` carries a genuine represented connected
  component, an actual group action whose homomorphism law is the cocycle, the
  actual semilinearity equation over the base action, and Mumford's exact
  affine-orbit hypothesis.
* `Va3EffectiveGaloisComponentDescent A` contains only the descended component,
  categorical quotient projection, and compatible actual base-change
  isomorphism.  `Va3MumfordGaloisEffectivityTheorem D` is the deliberately
  external actual-object-indexed boundary for `[Mu1, p. 112]` plus the standard
  Galois pullback identification; it contains no open component, pro-etale
  factorization, EP transfer, or target-ICM conclusion.

Exact first missing source step: construct the selected generic components
and their generic-fibre identification from Va3 3.2.14--3.2.15 and the actual
finite Shimura map, then use the source EP to construct the semilinear action
and prove the affine-orbit condition.  Apply the effectivity boundary and
compare the descended component with the target normalization; its strict
base change must then construct `Va3StrictHenselianComponentComparison`.

Verification passed: direct Lean checking of
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` and
`lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData
RequestProject.Vasiu.R6Regression` (8062 jobs), followed by `lake build
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.R6ProEtaleRegression
RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R7Regression` (8153
jobs).  The focused axiom prints report only `propext`, `Classical.choice`, and
`Quot.sound`; the changed R6 production/regression files contain no `sorry`,
`admit`, `sorryAx`, or custom `axiom`; and `git diff --check` passes.

Failed approach worth retaining: `FiniteLevel.HeckeAction` is not available
through the earlier transitive imports; the production module must import
`FiniteLevelIntegralModels` explicitly before declaring the Galois actions.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 finite target-to-cover map and generic component comparison)

This cycle followed Va3 §2.4, 3.2.7(3), 3.2.14--3.2.15, and Lemma 6.2.3
line 4712, together with GST §8.2.4.  It corrects the preceding implicit
identification of the GST map `G₂ → G` with the distinct finite comparison
between the target and auxiliary Hodge-cover quadruples used in Va3 6.2.3.

Mathematical/source progress:

* `CorrectedPreabelianTransferData` now carries the actual represented map
  `G₂ → G₁` obtained after Va3's toric-part/quasi-fibre-product
  replacement, its actual datum and hyperspecial-level compatibility, and the
  commuting equation identifying its derived restriction with the inverse of
  the carried `G₁^der ≅ G₂^der`.  These are source objects and relations,
  not geometric conclusions.
* The cover prime is transported across the actual equality
  `E(G₁,X₁) = E(G,X)`; lying over `v` is proved by the general
  `ReflexPrimeDatum.liesOver_transport_source` theorem.
  `targetToCoverFiniteMap` therefore constructs the actual Va3 finite
  quadruple map, and `targetToCoverGenericFunctoriality` constructs its actual
  integral generic Shimura morphism.
* Over an actual finite Galois base, `genericComparisonOverExtension` is the
  actual base change of that morphism.  `Va3GenericComponentComparison`
  records genuine connected components, an isomorphism whose equation makes
  it the restriction of this morphism, and the actual geometric-connectedness
  property used at Va3 line 4712.

Deliberately external cited theorem: canonical Shimura component geometry is
retained only in `Va3Remarks3214And3215ComponentTheorem D`, indexed by the
actual finite map, Galois base, schemes, morphism, and components.  This is
Va3 3.2.14--3.2.15, whose proof is the `ℤ_(p)` variant of Deligne
`[De1, 1.15]`.  Its output contains no Galois action, effective descent, open
component, pro-etale factorization, EP transfer, or target ICM conclusion.
The existing Mumford effectivity boundary remains exactly `[Mu1, Ch. III,
§12, Thm. 1, pp. 111--112]`.

Exact first missing source step: use the auxiliary source model's actual EP to
extend the generic Galois action on the selected component; prove the action,
cocycle, and semilinearity equations by EP uniqueness; and verify Mumford's
affine-orbit hypothesis.  Then apply the existing effectivity boundary and
compare the descended component with the target normalization.

Verification passed: direct Lean checking of
`CorrectedPreabelianTransferSourceData.lean`; `lake build
RequestProject.Conditional.CorrectedPreabelianTransferSourceData
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.R6ProEtaleRegression
RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R7Regression` (8153
jobs); and `git diff --check`.  Focused axiom prints report only `propext`,
`Classical.choice`, and `Quot.sound`; the changed production/regression files
contain no `sorry`, `admit`, `sorryAx`, or custom `axiom`.

Failed approaches worth retaining: the old GST target-to-base map cannot
stand in for Va3's target-to-cover map; an isomorphism of derived groups does
not manufacture the latter.  Dependent elimination on the projected reflex-
field equality fails, so lying-over transport must be proved once for general
reflex-field variables.  After changing a production declaration, rebuild
its `.olean` before interpreting downstream unknown-field errors.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 EP extends generic semilinear maps over the Galois base)

This cycle followed the reverse implication of Va3 Lemma 6.2.3 at line 4712,
especially “due to the EP ... we have a natural Galois-descent datum”, together
with Va3 3.2.2(4) and 3.2.3.3.

Mathematical/source progress:

* `Va3FiniteGaloisBase.SourceExtensionData D E` now records exactly the
  cartesian generic square and healthy-regular test-class base-change theorem
  for the actual composite source map to the actual finite Galois extension.
  It contains no component action or descent conclusion.
* `sourceModel_extensionProperty` proves EP ascends from the existing auxiliary
  ICM, and `sourceModel_isICM` proves the full base-changed ICM statement with
  its canonical generic-fibre isomorphism.
* `SchemeConnectedComponent.connectedSpace` proves the carrier of the actual
  represented component is connected.  `sourceComponent_smooth` and
  `twistedSourceComponent_smooth` prove the component and each Galois-twisted
  component structure are permitted smooth tests.
* `extendGenericSemilinearMap` now proves, by the actual source EP, that every
  correctly typed generic morphism from a Galois-twisted selected component to
  the auxiliary source model extends uniquely to an integral morphism whose
  structure equation is the required semilinearity.  No action, cocycle, or
  factorization through the selected component is assumed.

Deliberately external cited input: only the behavior of Vasiu's healthy test
class under this actual base change remains in `SourceExtensionData`, exactly
as invoked by Va3 3.2.2(4) and 3.2.3.3; pinned Mathlib has no abelian schemes.
The previously recorded Mumford effectivity boundary remains `[Mu1, Ch. III,
§12, Thm. 1, pp. 111--112]` and was not enlarged or applied this cycle.

Exact first missing source step: construct the canonical generic semilinear
maps on the selected component from `Va3GenericComponentComparison`; use the
proved EP uniqueness to show their extensions preserve that component and
satisfy identity/cocycle laws; then prove Mumford's affine-orbit hypothesis.

Verification passed: direct Lean checking and targeted build of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; direct
checking of `R6Regression`; and `lake build` of `R6Regression`,
`R6ProEtaleRegression`, `TargetMSpine`, and `R7Regression` (8153 jobs).
Focused axiom prints for EP ascent and semilinear extension report only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `admit`, `sorryAx`,
or custom axiom occurs in the changed production/regression modules, and
`git diff --check` passes.

Failed Lean approaches worth retaining: declarations below
`SchemeConnectedComponent` cannot reference `Va3FiniteGaloisBase` before that
carrier is declared; place the source-specific component lemmas after the
Galois source-model definitions.  For the twisted structure, unfold it with
`change` and install `IsIso (E.action σ).toHom` through `AutOver.toIso` before
asking typeclass search for smoothness.  Rebuild the production `.olean`
before checking downstream regression declarations.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 canonical generic Galois component action)

This cycle followed Va3 Lemma 6.2.3 line 4712, especially the selected
component `C` of the generic image and the “natural Galois-descent datum”,
together with Va3 3.2.14--3.2.15.

Mathematical/source progress:

* `Va3FiniteGaloisBase` now contains the actual action on the finite Galois
  fraction-field cover and its compatibility with the integral action through
  the generic inclusion; the generic descent datum is therefore typed on the
  actual field extension rather than inferred from the integral action.
* `Va3GenericComponentComparison` now retains Vasiu's genuine component `C`
  over the target reflex field and an actual restriction isomorphism from its
  scalar extension to the selected target component over the Galois field.
* `genericBaseChangeAction` constructs the canonical group action on that
  scalar extension.  `targetAction` and `coverAction` transport it through the
  actual scalar-extension and finite-Shimura component isomorphisms.
  `targetAction_semilinear` and `coverAction_semilinear` prove the exact
  semilinearity equations.  Identity and cocycle follow from the constructed
  `HeckeAction` group homomorphisms and are not caller fields.

The deliberately external component input remains exactly Va3
3.2.14--3.2.15, the `Z_(p)` analogue of Deligne `[De1, 1.15]`; it now returns
the source-selected component `C` together with its actual scalar-extension
identification.  Mumford's effectivity theorem remains the unchanged boundary
`[Mu1, Ch. III, §12, Thm. 1, pp. 111--112]` and was not applied this cycle.

Exact first missing source step: construct the actual generic-fibre
identification between the selected integral component
`C''_p ⊆ E.sourceModel` and `Va3GenericComponentComparison.coverComponent`.
Use it to transport `coverAction` to the generic fibre of `C''_p`, apply the
proved `extendGenericSemilinearMap`, prove by connectedness and EP uniqueness
that the extensions preserve `C''_p` and satisfy the integral action laws,
and then verify Mumford's affine-orbit hypothesis.

Verification passed: direct Lean checking of
`CorrectedPreabelianTransferSourceData.lean`; `lake build` of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData` and
`RequestProject.Vasiu.R6Regression` (8062 jobs); and `lake build` of
`R6Regression`, `R6ProEtaleRegression`, `TargetMSpine`, and `R7Regression`
(8153 jobs).  The focused axiom print for
`corrected_transfer_generic_component_action_is_constructed` reports only
`propext`, `Classical.choice`, and `Quot.sound`; the changed production and
regression files contain no `sorry`, `admit`, `sorryAx`, or custom axiom.

Failed Lean approaches worth retaining: pullback-lift compatibility goals do
not close by `simp` alone; use the actual `pullback.condition` after rewriting
the `AutOver.toHom_over` equation.  For transported component maps, normalize
composition in the direction needed before rewriting the restriction
equation; indiscriminate `Category.assoc` can hide the exact sub-composite.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 source component action extended by EP)

This cycle followed Va3 Lemma 6.2.3 line 4712, especially the actual open-and-closed component `C'_p`, its Galois-base extension `C''_p`, and “due to the EP ... we have a natural Galois-descent datum”, together with Va3 3.2.3(1)--(2) and 3.2.14--3.2.15.

Mathematical/source progress:

* `Va3SourceIntegralComponent D E C` is now the smallest actual carrier for `C''_p`: a genuine represented connected component of `E.sourceModel`, actual ambient and component generic-fibre isomorphisms, and the commuting restriction equation.  It contains no action or descent conclusion.  The canonical-Shimura-component boundary now returns this actual object because the concrete project ICM predicate deliberately omits Va3's prime-to-`p` component action.
* `Va3FiniteGaloisBase.twistedGenericFibreIso` constructs the actual pullback isomorphism from the Galois-twisted component generic fibre to the ordinary one using the proved compatibility of the integral and generic base actions.
* `Va3SourceIntegralComponent.genericAction` transports the already constructed Shimura-component action; its semilinearity is proved.  `genericSemilinearMap` converts it to the correctly typed morphism from the twisted generic fibre into the whole source-model generic fibre, and `extendedSemilinearMap` is constructed by the already proved source EP with its generic restriction equation proved.  Identity/cocycle laws are inherited generically from an actual `HeckeAction`, not supplied as fields.

Deliberately external cited input: the component comparison/selection boundary remains actual-object-indexed canonical Shimura geometry: Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne `[De1, 1.15]`, plus the actual source-ICM component `C'_p` explicitly selected at Va3 line 4712 (cf. Va3 3.2.3(1)--(2)).  It outputs no Galois action, effectivity, target open component, pro-etale factorization, EP transfer, or ICM conclusion.  Mumford `[Mu1, Ch. III, §12, Thm. 1, pp. 111--112]` is unchanged and was not applied.

Exact first missing source step: prove that each constructed `extendedSemilinearMap` factors through the selected actual source component `C''_p`.  Then use EP uniqueness to prove the integral identity/cocycle laws and verify Mumford's affine-orbit hypothesis before applying the existing effectivity boundary.

Verification passed: repeated direct Lean checking of `CorrectedPreabelianTransferSourceData.lean`; direct Lean checking of `R6Regression.lean`; `lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; and `lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData RequestProject.Vasiu.R6Regression RequestProject.Vasiu.R6ProEtaleRegression RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R7Regression` (8153 jobs).  The focused regression axiom print for `corrected_transfer_source_integral_component_action_extends_by_ep` reports only `propext`, `Classical.choice`, and `Quot.sound`.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 EP extension preserves `C''_p`)

This cycle formalized Va3 Lemma 6.2.3 line 4712, from “due to the EP ... we
have a natural Galois-descent datum” through preservation of the selected
integral component `C''_p`.

Mathematical statement proved: every constructed `extendedSemilinearMap`
lands in the actual represented component `C''_p`.  Smoothness supplies an
actual point of each twisted generic fibre; the generic factorization gives a
nonempty intersection with the clopen component; connectedness forces full
range containment.  `componentSemilinearMap` is consequently constructed as
an actual component endomorphism, with its factorization, integral
semilinearity, and equality with the canonical generic Shimura-component map
all proved.  No preservation or action-law conclusion was added as a field.

Deliberately external cited theorems are unchanged: the component selection
and comparison remains Va3 3.2.14--3.2.15 / the `Z_(p)` form of Deligne
`[De1, 1.15]`; effective descent remains Mumford `[Mu1, Ch. III, §12, Thm. 1,
pp. 111--112]`, not yet applied.

Exact first missing source step: use EP uniqueness and the generic
`HeckeAction` identity/cocycle laws to prove the corresponding integral laws
for `componentSemilinearMap`, package the actual
`Va3GaloisComponentDescentDatum` action, and then prove its affine-orbit
hypothesis before invoking Mumford effectivity.

Verification passed: direct Lean checking and targeted build of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; direct
Lean checking and targeted build of `RequestProject.Vasiu.R6Regression`.  The
new focused regression theorem
`corrected_transfer_ep_extension_preserves_source_component` reports only
`propext`, `Classical.choice`, and `Quot.sound`.

Failed Lean approaches worth retaining: generic-fibre nonemptiness cannot be
assumed from the component carrier; derive it from smooth universal openness
over the integral Galois base and the explicit zero-prime image of
`Spec Frac(O)`.  Rewriting a component factorization inside the dependent
proof argument of `genericFibreMap` fails; use
`ICMGeometry.genericFibreMap_congr` after proving the generic-fibre pullback
square instead.

General Target M remains open.  No indispensable user artifact is missing, and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 integral Galois action constructed)

This cycle formalized Va3 Lemma 6.2.3 line 4712, specifically the identity
and cocycle part of the “natural Galois-descent datum” on the actual component
`C''_p`.

Mathematical statement actually proved: the already constructed integral
component maps satisfy `componentSemilinearMap A 1 = 𝟙` and
`componentSemilinearMap A (sigma * tau) = componentSemilinearMap A tau ≫
componentSemilinearMap A sigma`.  The proof first types the `tau` map from the
`(sigma * tau)`-twist to the `sigma`-twist and identifies its generic fibre by
untwisting and retwisting around the canonical generic `HeckeAction`; source
EP uniqueness then lifts the generic laws.  `componentAut` constructs the
inverse from `sigma⁻¹`, and `componentAction` is the resulting actual
`FiniteLevel.HeckeAction` over the target reflex base with its integral
semilinearity equation proved.  No action law or descent conclusion was added
as a field.

Deliberately external cited theorems are unchanged: source-component
selection/comparison is Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne
`[De1, 1.15]`; effective finite-group/Galois descent remains Mumford
`[Mu1, Ch. III, §12, Thm. 1, pp. 111--112]` and was not applied or enlarged.

Exact first missing source step: prove Mumford's actual affine-orbit
hypothesis for `componentAction`—for every point of `C''_p`, one affine open
must contain its finite Galois orbit.  Then construct
`Va3GaloisComponentDescentDatum`, apply the existing effectivity boundary,
and compare the descended component with the target normalization before the
strict-henselian comparison.

Verification passed: direct Lean checking of
`CorrectedPreabelianTransferSourceData.lean`; `lake build
RequestProject.Conditional.CorrectedPreabelianTransferSourceData
RequestProject.Vasiu.R6Regression` (8062 jobs); and `lake build
RequestProject.Vasiu.R6Regression RequestProject.Vasiu.R6ProEtaleRegression
RequestProject.Vasiu.TargetMSpine RequestProject.Vasiu.R7Regression` (8153
jobs).  The focused axiom print for
`corrected_transfer_integral_component_galois_action_is_constructed` reports
only `propext`, `Classical.choice`, and `Quot.sound`; the changed production
and regression modules contain no `sorry`, `admit`, `sorryAx`, or custom
axiom; and `git diff --check` passes.

Failed Lean approaches worth retaining: the generic fibre of the composite
cannot be rewritten without explicitly supplying the intermediate twisted
base equation; use `componentSemilinearMap_twisted_over` as the `hv` argument
to `genericFibreMap_comp`.  For the pullback structure coordinate, reassociate
locally before rewriting semilinearity—global association normalization hides
the needed sub-composite.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 affine orbits and effective component descent)

This cycle formalized Va3 Lemma 6.2.3 line 4712 from the constructed natural
Galois-descent action through “this together with [Mu1, p. 112] implies that
the Galois-descent datum is effective,” using the actual component comparison
of Va3 3.2.14--3.2.15.

Mathematical statement actually proved: the canonical Galois action on the
scalar-extended source model fixes its projection to the original source
model.  The one added canonical-Shimura boundary equation,
`BaseChangeCompatibility`, says only that the selected generic component
action is the restriction of this actual scalar-extension action; it contains
no affine-orbit or descent conclusion.  EP uniqueness then proves that the
constructed integral component action fixes the actual projection
`sourceProjection`.  This projection is affine because it is a closed
component immersion followed by the affine arithmetic base-change
projection.  Therefore every orbit lies in the inverse image of one affine
neighbourhood of its common image, proving
`componentAction_orbit_hasAffineOpen`.  The actual
`Va3GaloisComponentDescentDatum` is constructed, and applying the existing
effectivity boundary produces the actual `Va3EffectiveGaloisComponentDescent`.

Deliberately external cited theorems: the new generic compatibility is part
of the existing actual-object-indexed Va3 3.2.14--3.2.15 canonical component
boundary, the `Z_(p)` form of Deligne `[De1, 1.15]`.  The only effectivity step
remains Mumford, *Abelian Varieties*, Ch. III, §12, Thm. 1, pp. 111--112
(`[Mu1, p. 112]` in Va3), now applied only after its affine-orbit premise has
been proved internally.

Exact first missing source step: compare the descended component produced by
`effectiveGaloisComponentDescent` with the actual target normalization, then
derive the strict-henselian connected-component isomorphism in the final
sentence of Va3 Lemma 6.2.3.

Verification passed: direct Lean checking and targeted build of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; direct
Lean checking of `RequestProject.Vasiu.R6Regression`; and `lake build` of
`R6Regression`, `R6ProEtaleRegression`, `TargetMSpine`, and `R7Regression`
(8153 jobs).  The focused axiom prints for the affine-orbit theorem and the
constructed Mumford application report only `propext`, `Classical.choice`,
and `Quot.sound`.

Failed Lean approaches worth retaining: the integral Galois action is over
the target reflex base, so its preservation of the composite source-base map
must first be stated as `action_toHom_sourceBase`; rewriting
`AutOver.toHom_over` directly against the composite cannot match.  For the
pullback action, use raw `pullback.fst`/`pullback.snd` legs while constructing
the automorphism, then unfold the `ICMBaseChange` abbreviations only in the
public projection lemmas.  For pointwise orbit invariance, change the
`congrArg` result directly to the desired equality of base-map values rather
than rewriting `Scheme.Hom.comp_apply` under a coercion.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 descended component maps to `M_{O_(v₂)}`)

This cycle formalized the first comparison step after effective Galois
descent in Va3 Lemma 6.2.3 line 4712: the descended component `C_p` now has
its actual morphism to the target ambient model rather than merely a
structure morphism to the target reflex base.

Mathematical statement actually proved: the selected source component over
the finite Galois base maps to the actual pullback `M_{O_(v₂)}` through
`M₁ → M` and the target-base coordinate.  The previously constructed
integral Galois action fixes this map, coordinatewise.  The categorical
quotient universal property therefore constructs a unique morphism
`descendedToAmbient` from the Mumford-descended component; its pullback along
the quotient projection is the original source-component map, and it is
proved to lie over `Spec O_(v₂)`.  No ambient map or normalization conclusion
was added as a field of the effectivity theorem.

Deliberately external cited theorems are unchanged: canonical component
selection/comparison is Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne
`[De1, 1.15]`; quotient effectivity is Mumford, *Abelian Varieties*, Ch. III,
§12, Thm. 1, pp. 111--112 (`[Mu1, p. 112]`).

Exact first missing source step: construct the actual generic-fibre
isomorphism between the descended component and
`Va3GenericComponentComparison.targetComponentOverBase`, compatible with
`descendedToAmbient`.  Then use it to prove that `descendedToAmbient` is the
normalization of `M_{O_(v₂)}` in that target generic component, identify it
with an open component of the full constructed target normalization, and
derive the strict-henselian component comparison.

Verification passed: direct Lean checking of
`CorrectedPreabelianTransferSourceData.lean`; targeted builds of that
production module and `R6Regression`; and downstream builds of
`R6ProEtaleRegression`, `TargetMSpine`, and `R7Regression`.  The focused axiom
print for `corrected_transfer_effective_component_maps_to_target_ambient`
reports only `propext`, `Classical.choice`, and `Quot.sound`; the changed
production/regression files contain no `sorry`, `admit`, `sorryAx`, or custom
axiom; `git diff --check` passes.

Failed Lean approach worth retaining: rewriting component semilinearity under
the final base-map composition is association-sensitive.  Apply `congrArg`
to postcompose the already proved semilinearity equality by `E.base.baseMap`,
then simplify `AutOver.toHom_over`; repeated global `Category.assoc` rewrites
hide the matching subexpression.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 descended generic component after Galois extension)

This cycle formalized the next comparison after the effective component
descent in Va3 Lemma 6.2.3 line 4712, using the component identifications of
Va3 3.2.14--3.2.15.

Mathematical statement actually proved: after extension to the actual finite
Galois fraction field, the generic fibre of the Mumford-descended component is
isomorphic to the scalar extension of Vasiu's selected target generic
component.  `descendedGenericOverExtensionIso` is constructed by taking the
generic fibre of the effective descent base-change isomorphism.
`descendedTargetGenericComparisonOverExtension` then composes it with the
actual source-component generic identification, the actual finite-Shimura
component comparison, and the actual target-component scalar-extension
identification.  Its equation over the extension field is proved.  No
normalization, open-component, EP, or target-ICM conclusion is assumed.

Deliberately external cited theorems are unchanged: canonical component
selection/comparison is Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne
`[De1, 1.15]`; effective quotient existence is Mumford, *Abelian Varieties*,
Ch. III, Section 12, Theorem 1, pp. 111--112 (`[Mu1, p. 112]`).

Exact first missing source step: prove that
`descendedTargetGenericComparisonOverExtension` is compatible with the actual
Galois descent data (or the corresponding fpqc Cech relation), descend it to
an isomorphism from the generic fibre of the descended component to
`C.targetComponentOverBase`, and prove compatibility with
`descendedToAmbient`.  Only then identify the descended morphism with the
normalization component and derive the strict-henselian comparison.

Verification passed: direct Lean checking of
`CorrectedPreabelianTransferSourceData.lean`; targeted build of that production
module and `R6Regression` (8062 jobs); and downstream build of `R6Regression`,
`R6ProEtaleRegression`, `TargetMSpine`, and `R7Regression` (8153 jobs).  The
focused axiom print for
`corrected_transfer_descended_generic_component_matches_after_galois_extension`
reports only `propext`, `Classical.choice`, and `Quot.sound`; the changed R6
production/regression files contain no `sorry`, `admit`, `sorryAx`, or custom
axiom; and `git diff --check` passes.

Failed Lean approaches worth retaining: rewriting through
`genericFibreMapIso` requires exposing its generated `_hom` lemma first;
dependent `change` on the full composite can exhaust elaboration heartbeats.
For the canonical base-change comparison, normalize `e.symm.hom` with
`Iso.symm_hom` before applying `Iso.inv_hom_id_assoc`.  The final component
equation requires right-associating only after the two inverse component
comparisons have been rewritten.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: Va3 6.2.3 generic component comparison descended to the target field)

This cycle formalized the effective Galois descent step in Va3 Lemma 6.2.3
line 4712, immediately after the invocation of Mumford `[Mu1, p. 112]`.

Mathematical relation represented: `SourceExtensionData` now says that
generic scalar extension along the actual finite Galois fraction-field map
is a global fpqc torsor for the actual Galois action.  This is the
scheme-theoretic double-overlap relation of Vasiu's finite Galois extension;
it contains no selected-component, normalization, EP, or ICM conclusion.
The finite-level categorical quotient is derived from this torsor clause.

Mathematical statement actually proved: the generic-fibre comparison
constructed after Galois extension is equivariant.  Its morphism and inverse
therefore descend separately through the actual fpqc quotient, and quotient
extensionality proves that they are inverse.  The resulting
`descendedTargetGenericComparison` is an actual isomorphism over the target
reflex fraction field from the generic fibre of the Mumford-descended
component to `C.targetComponentOverBase`.
`descendedTargetGenericComparison_over` proves its equation over the target
generic Shimura variety.  No normalization or open-component conclusion is
assumed.

Deliberately external cited theorems are unchanged: canonical component
selection/comparison is Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne
`[De1, 1.15]`; effective component quotient existence is Mumford, *Abelian
Varieties*, Ch. III, Section 12, Theorem 1, pp. 111--112 (`[Mu1, p. 112]`).

Exact first missing source step: prove compatibility of
`descendedTargetGenericComparison` with the actual generic fibre of
`descendedToAmbient`.  Then identify `descendedToAmbient` with the
normalization in the selected target generic component, obtain the open
component of the constructed target normalization, and derive the
strict-henselian connected-component comparison in the last sentence of Va3
Lemma 6.2.3.

Verification passed: direct Lean checking of
`CorrectedPreabelianTransferSourceData.lean`; targeted build of that
production module and `R6Regression` (8069 jobs); and downstream build of
`R6Regression`, `R6ProEtaleRegression`, `TargetMSpine`, and `R7Regression`
(8160 jobs).  The focused axiom print for
`corrected_transfer_descended_generic_component_matches_over_target_field`
reports only `propext`, `Classical.choice`, and `Quot.sound`; the changed
production/regression files contain no `sorry`, `admit`, `sorryAx`, custom
axiom, `unsafe`, or `implemented_by`.

Failed Lean approaches worth retaining: equivariance alone cannot descend a
morphism until the finite Galois carrier exposes its actual generic fpqc
torsor/double-overlap relation.  A broader integral base-change action is not
needed here.  For the coordinate equivariance proof, post- and precomposition
must be applied with association kept explicit; indiscriminate
`Category.assoc` rewriting hides the relevant component equality.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: descended generic fibre identified as a connected component of the target generic Shimura variety)

This cycle continued the R6 Va3 Lemma 6.2.3 development from the point the
previous cycle left it. That cycle's recorded "exact first missing source
step" --- compatibility of `descendedTargetGenericComparison` with the generic
fibre of `descendedToAmbient` --- had already been discharged in the file as
`descendedTargetGenericComparison_toAmbient`, so the live frontier was the
next sentence of the source.

Mathematical statement actually proved:
`Va3EffectiveGaloisComponentDescent.descendedGenericComponent` exhibits the
generic fibre of the Mumford-descended component as an actual
`SchemeConnectedComponent` of the target generic Shimura variety, namely the
selected component `C`. Its inclusion is the descended generic comparison
followed by `C.targetComponentOverBase.inclusion`; open- and closed-immersion
instances come from the component structure of `C`, the marked point is
transported through the comparison, and the represented range is proved to be
exactly the genuine connected component by transporting
`C.targetComponentOverBase.range_eq_connectedComponent` along the
comparison's underlying homeomorphism.

This is the component in which Vasiu takes the normalization, so it is the
object the next step consumes. Nothing here assumes normalization, an open
component of the constructed target normalization, or any ICM conclusion.

Exact first missing source step (unchanged in kind, now with its input
available): identify `descendedToAmbient` with the normalization of
`M_{O_(v₂)}` in `descendedGenericComponent`, i.e. produce
`SchemeNormalization.IsNormalizationOfIn`
`(descendedGenericComponent.inclusion ≫ (D.targetGenericToBaseChange …).hom)`
`(descendedToAmbient …)`. `IsNormalizationOfIn g nu` unfolds to
`∃ e : N ≅ g.normalization, e.hom ≫ g.fromNormalization = nu`, so what is
needed is the universal property of the constructed normalization against the
descended component. After that: obtain the open-and-closed component `U` of
the constructed target normalization (the helper
`isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral` is
already in place and is what upgrades open to clopen), and finally construct
`Va3StrictHenselianComponentComparison`, which is declared but still has no
inhabitant.

Failed Lean approaches worth retaining: `congrArg (fun m : _ ⟶ _ => m.base)`
does not elaborate here --- the underscore morphism type is not concrete
enough for field notation. Use `Scheme.homeoOfIso` and its
`apply_symm_apply`/`surjective` instead, and unfold composition of base maps
with `show` rather than `simp only [TopCat.comp_app]`. `Scheme.comp_base` is
deprecated in favour of `Scheme.Hom.comp_base`.

Verification passed: direct Lean check of
`CorrectedPreabelianTransferSourceData.lean` (exit status read directly, not
through a pipe), and `lake build` of that module together with `TargetMSpine`
and `R6Regression` (8074 jobs). `#print axioms` on
`descendedGenericComponent` reports only `propext, Classical.choice,
Quot.sound`.

General Target M remains open. No indispensable user artifact is missing, and
neither stop marker should be created.

---

Authoritative continuation note (2026-08-25, local normalization and global
compact quotient): the detailed checkpoint titled "local normalization closed
and compact-quotient component induction is globally pro-etale" is the newest
mathematical state. The selected descended component is now proved to be the
actual relative normalization and its canonical comparison is an isomorphism.
The component-induced compact quotient projection is an actual global Vasiu
pro-etale cover, and target healthy-test generic-fibre density is derived from
the existing finite-Galois package rather than assumed.

The exact current frontier is the normal-flat generic-clopen extension theorem
for healthy regular target tests. Prove it and use it with the new density
theorem and local component EP to establish EP for
`componentInducedTargetModel`; then prove the finite-adelic compact-kernel /
ambient-equivariance statement needed for the quotient-to-open-locus map.
Do not retry arbitrary infinite-coproduct integrality without genuine
local-finiteness data, and do not add the desired ambient factorization as a
field.

General Target M remains open. No indispensable user artifact is missing, and
neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-25, newest authoritative: local normalization closed and compact-quotient component induction is globally pro-etale)

The highest-leverage edge remains R6, the construction of
`Va3Lemma623TransferTheorem`.  This cycle closed the selected-component
normalization step and advanced the global Va3 3.3.2 component-induction
criterion without adding a transfer conclusion as a field.

Mathematical progress made:

* `SchemeNormalization.normalizationGenericPrecomposeIso` proves that relative
  normalization is invariant under an isomorphic change of the specified
  generic source.  `normalizationDesc_isIso_of_isNormalization_id` and
  `IsNormalizationOfIn.comp_integral_id` prove normalization transitivity
  through an integral intermediate model.
* `smooth_genericFibreProj_isNormalization_id` proves, using Mathlib's
  `normalization_smoothBaseChange`, that a smooth model over an integrally
  closed domain is its own relative normalization in its generic fibre.
* Consequently
  `Va3EffectiveGaloisComponentDescent.descendedToAmbient_isNormalization`
  proves that the actual Mumford-descended component is the relative
  normalization of the target ambient model in the selected generic
  component, and `normalizationToDescendedComponent_isIso` proves that the
  canonical comparison morphism itself is an isomorphism.
* The new focused module `Va3ComponentNormalization.lean` transports
  smoothness and the healthy-regular extension property across that canonical
  isomorphism.
* The same focused module constructs
  `componentInducedCompactQuotientModel` and the actual coproduct projection
  from the full component-induced model.  The explicit
  `componentInducedProjectionPullbackIso` identifies this projection with the
  base change of the single compact-open quotient
  `C_p -> C_p/H_0` along the fold map.  Therefore
  `componentInducedCompactQuotientProjection_proEtale` proves the global
  projection is a Vasiu pro-etale cover.  Its base compatibility, quotient
  smoothness, and quotient local finite type are also proved.
* `SourceExtensionData.targetGenericFibre_dense` removes a prospective new
  assumption: every target healthy-regular test has dense generic fibre.  The
  proof ascends the test to the finite Galois base, uses the already carried
  density there, and descends density along the surjective scalar-extension
  projection.

Exact current theorem/frontier: the local normalization, its smoothness and
EP, the full generic component induction isomorphism, and the global
compact-level pro-etale cover are proved.  What presently prevents the
component-induced model from being an actual target ICM is the source theorem
that a clopen decomposition of the generic fibre of a healthy regular test
scheme extends uniquely over the test scheme.  Vasiu's definition supplies
this through regularity/normality and flatness over the DVR, but the deliberately
opaque `HealthyRegularTestClass` exposes neither normality nor this clopen
extension consequence.  Density is no longer missing.  After componentwise EP,
the remaining ambient-locus edge is the compact-kernel/Hecke-equivariance
compatibility needed to factor the compact quotient into the target ambient
model and identify its image as the required open locus.

Failed approaches worth retaining:

* Do not assert that arbitrary coproducts of integral morphisms are integral.
  The scratch arbitrary-normalization proof correctly failed because an
  infinite coproduct projection need not be quasi-compact or affine.  Such a
  normalization assembly requires actual local-finiteness data; it cannot be
  obtained from componentwise integrality alone.
* Generic-fibre density by itself does not give existence of an extension into
  a coproduct.  It gives uniqueness of the component index, but existence
  still requires extending generic clopen pieces.  Do not add a false generic
  `HasExtensionProperty`-under-coproduct theorem.
* The current `Va3TargetComponentCompactQuotientData` has no relation between
  its compact subgroup and `descendedToAmbient`.  A quotient-to-ambient map
  cannot be manufactured from its universal property until the source-level
  compact-kernel/equivariance statement is represented and proved; do not add
  the desired factorization itself as a field.
* Stale imported `.olean` files caused earlier unknown-constant failures.  The
  smaller `SchemeNormalization` dependency was built first.  Direct dependent
  rewriting of morphism equalities also failed; the successful normalization
  proof uses the equality-transport theorem and explicit `calc`/`rw` steps.

Exact next mathematical action: formalize the normal-flat generic-clopen
extension theorem for Vasiu healthy regular test schemes at the narrow source
boundary, then use it together with
`SourceExtensionData.targetGenericFibre_dense` and the already proved local
component EP to prove `HasExtensionProperty` for
`componentInducedTargetModel`.  Continue next with the finite-adelic
compact-kernel/equivariance theorem that produces the quotient-to-ambient open
locus.

Verification levels for this checkpoint:

* PROBE PASSES: generic-source normalization invariance; normalization
  transitivity; smooth generic-fibre normalization; all local normalization
  consequences; compact-quotient pullback/pro-etale induction; target healthy
  generic-fibre density.
* PRODUCTION SOURCE CHECK PASSES: `SchemeNormalization.lean`, the giant Va3
  source through `normalizationToDescendedComponent_isIso`, and the focused
  `Va3ComponentNormalization.lean` including target density.
* MODULE BUILD / `.olean` REFRESH PASSES: `SchemeNormalization`, the giant Va3
  module through the canonical normalization comparison, and the final focused
  component-normalization module including target healthy-test density.
* DOWNSTREAM REGRESSION: not run; this is not yet the closure of the R6
  milestone and no downstream consumer imports the new focused module.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-25, newest authoritative: Va3 6.2.3 component smoothness and extension property descended)

This cycle began with a whole-project rescan of the directives, current
state, roadmap, recent history, Target-M spine, R6 production module, pinned
Mathlib support, and the source text of Va3 Lemma 6.2.3.  The rescan corrected
the previous checkpoint's ordering: at Va3 line 4712 Mumford effectivity first
produces `C_p`, and the next source assertion is that `C_p` has the extension
property because `C''_p` has it and the reflex-ring extension is etale.  A
relative-normalization identification is needed later by GST 8.2.4, but it is
not the immediate missing sentence of Va3 6.2.3.

Mathematical progress made:

* `SourceExtensionData.genericFibre_dense` now records the exact consequence
  of the source definition of a healthy regular test scheme used
  componentwise: flatness over the DVR makes its generic fibre dense.  This
  repairs information erased by the deliberately opaque
  `HealthyRegularTestClass` carrier; it is not a component or target-model
  conclusion.
* `Va3SourceIntegralComponent.sourceComponent_extensionProperty` is proved.
  A generic morphism into `C''_p` is extended into the ambient source ICM;
  density of the test generic fibre and closedness of the selected clopen
  component force the whole extension to land in that component; the open
  immersion gives the factorization, and ambient EP gives uniqueness.
* `Va3EffectiveGaloisComponentDescent.descendedComponent_smooth` is proved by
  fppf descent of smoothness along the actual finite etale Galois base, using
  `baseChangeIso` to identify the pullback with the selected smooth source
  component.
* `SourceExtensionData.targetCartesian` and
  `targetHealthyBaseChange` state the actual Va3 3.2.2(4)/3.2.3.3 source facts
  for the finite etale target leg.  From them,
  `Va3SourceIntegralComponent.descendedComponent_extensionProperty` transports
  source-component EP across `baseChangeIso` and applies the already proved
  fpqc EP-descent theorem.  Thus the Mumford-descended `C_p` now has the target
  healthy-regular extension property as a theorem, not a stored conclusion.

Exact current theorem/frontier: the local component `C_p` is now formally
represented with its two essential Va3 properties, smoothness and EP, and its
generic fibre is already the proved target connected component.  The next
missing source mathematics on the shortest Target-M path is the remainder of
Va3's reduction through 3.3.2: construct the stabilizer action on `C_p` and a
compact-open quotient for which `C_p` is a pro-etale cover.  That component
quotient is what reconstructs the full target integral model and connects the
proved component mathematics to `Va3Lemma623TransferTheorem`.  Only after that
reconstruction should the GST relative-normalization/open-and-closed-locus
identification be completed.

Failed approaches worth retaining:

* Rewriting smoothness directly through `baseChangeIso_commutes` did not match
  Mathlib's displayed `pullback.snd`; an explicit `change` to
  `ICMBaseChange.baseChangeStruct` exposes the correct term.
* There is no registered `Mono` instance for a generic-fibre map induced by an
  open immersion.  Component EP must use `genericFibre_hom_ext`, cancel the
  actual component inclusion on the model projection, and use the base
  equation on the generic structure projection.
* The earlier proposal to add normality/integrality/dominance fields directly
  to the effective-descent output is premature and not supported by the Va3
  sentence at this point.  Pinned Mathlib also has no scheme-level normality
  predicate suitable for that route.
* Integrality of `sourceProjection` or `toTargetAmbientOverExtension` is not
  inferable from existing instances.  A later normalization proof must first
  construct the iterated-base-change factorization through
  `coverNormalizationOverTargetPrime` (or prove the corresponding fpqc
  descent theorem); it must not assume the final normalization predicate.

Verification passed: direct Lean checking and targeted `lake build` of
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`.  The build
reports only the pre-existing `simp` lint warnings and the standard
`propext`, `Classical.choice`, and `Quot.sound` axiom set.

Exact next mathematical action: define the actual target-component stabilizer
action on the descended `C_p` from the already carried prime-to-`p` action,
then prove the compact-open quotient map is a surjective pro-etale cover and
use its Hecke translates to reconstruct the target model required by
`Va3Lemma623TransferTheorem`.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Invocation checkpoint - Target M continuation (2026-08-24, newest authoritative: descended generic component in canonical form; normalization step identified as a genuine new source input)

Continuing the same R6 frontier.

Mathematical progress: `descendedGenericComponent_over` and
`descendedGenericComponent_inclusion_toAmbient` restate the two proved
compatibilities against `descendedGenericComponent`, which is the form in
which the normalization step consumes them --- the generic fibre of `C_p`,
viewed inside `Sh(G₂,X₂)/H_{2p}` through its own connected component,
followed by the generic-to-model map, is the generic restriction of
`descendedToAmbient`, and the component lies over the target reflex field.

Boundary finding, recorded so the next cycle does not attempt it blind. The
next source step is

```
SchemeNormalization.IsNormalizationOfIn
  ((descendedGenericComponent …).inclusion ≫ (D.targetGenericToBaseChange …).hom)
  (descendedToAmbient …)
```

and it **cannot** be proved from the present carriers. `IsNormalizationOfIn g nu`
unfolds to `∃ e : N ≅ g.normalization, e.hom ≫ g.fromNormalization = nu`, so it
needs the universal property of the constructed normalization against
`Q.descendedComponent`. Inspection of `Va3EffectiveGaloisComponentDescent`
shows it carries only the descended model, the quotient projection and its
universal property, and the base-change comparison --- no normality of the
descended component, no integrality or finiteness of `descendedToAmbient`,
and no dominance of its generic restriction. Those are exactly the hypotheses
Vasiu uses at this point, and at least one of them has to enter as a new
source-indexed input on `Va3EffectiveGaloisComponentDescent` (or on a
successor structure) before the normalization identification is expressible,
let alone provable. Adding it as a bare `Prop` field would be the
conclusion-shaped scaffolding the MATH-FIRST directive forbids, so it must be
indexed by the actual schemes and morphisms involved.

Exact next mathematical action: extend the descent carrier with the actual
normality/integrality data Vasiu invokes (normal `descendedComponent`,
integral `descendedToAmbient`, dominant generic restriction), each typed
against the actual objects already present, then prove
`IsNormalizationOfIn` from the normalization's universal property. After that:
the open-and-closed component `U` of the constructed target normalization ---
the helper `isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral`
is already in place and is what upgrades open to clopen --- and finally an
inhabitant of `Va3StrictHenselianComponentComparison`, which is still declared
without one.

Verification passed: direct Lean check of the module (exit status read
directly), and `lake build` of it with `TargetMSpine` and `R6Regression`
(8074 jobs).

General Target M remains open. No indispensable user artifact is missing, and
neither stop marker should be created.

---

Authoritative continuation note (2026-08-25): the checkpoint titled
"Va3 6.2.3 component smoothness and extension property descended" above
supersedes the preceding normalization-first frontier.  Direct Lean checking,
the targeted production-module build, and downstream builds of
`RequestProject.Vasiu.TargetMSpine` and `RequestProject.Vasiu.R6Regression`
all pass.  The exact next mathematical action is the stabilizer action and
compact-open pro-etale component quotient described in that checkpoint; do
not add normalization-shaped fields to the Mumford effectivity carrier first.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Authoritative continuation note (2026-08-25, Va3 3.3.2 frontier): the
checkpoint titled "Va3 3.3.2 stabilizer action and compact quotient reached"
above supersedes both earlier normalization-first and stabilizer-next notes.
The stabilizer action and actual compact-open pro-etale quotient are now in
the checked production module.  The exact next mathematical action is the
component-induction coproduct/gluing theorem assembling ambient Hecke
translates of `C_p` into the full target integral canonical model, followed
by comparison with the constructed target normalization.  Downstream builds
of `RequestProject.Vasiu.TargetMSpine` and
`RequestProject.Vasiu.R6Regression` also pass against this production change.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker should be created.

---

Authoritative continuation note (2026-08-25, finite/integral normalization
frontier): the detailed checkpoint titled "descended component
finite/integral and canonical normalization comparison constructed" above is
the newest mathematical state. The component-induction generic isomorphism,
finite/integral descent of `descendedToAmbient`, and the canonical
`normalizationToDescendedComponent` with both factorization equations are now
in production. The exact next action is to prove that the generic-fibre
projection of a smooth model over the integrally closed reflex DVR has
identity relative normalization, using Mathlib's
`normalization_smoothBaseChange`; combine this with normalization transitivity
across `descendedToAmbient` to make the canonical comparison an isomorphism.
Then assemble the component normalization isomorphisms and compact quotients
to construct `Va3Lemma623TransferTheorem`.

The failed direct route through fpqc descent of `IsAffineHom` must not be
retried: pinned Mathlib has no such descent theorem. The successful finite
descent proof uses universal closedness, separatedness, local finite type,
and the finite-fibre argument through `hpb.flip.isoPullback` and
`Scheme.Pullback.exists_preimage_pullback`.

---

Authoritative continuation note (2026-08-25, final current frontier): the
detailed checkpoint titled "local normalization closed and compact-quotient
component induction is globally pro-etale" is the newest mathematical state.
The selected descended component is its actual relative normalization, its
canonical comparison is an isomorphism, the component-induced compact quotient
projection is globally Vasiu pro-etale, and target healthy-test generic-fibre
density is a theorem of the existing finite-Galois package.

The exact next mathematical action is the normal-flat generic-clopen extension
theorem for healthy regular target tests, followed by the EP proof for
`componentInducedTargetModel`. Then prove the compact-kernel / ambient-Hecke
equivariance needed to map the quotient model to the required open ambient
locus. The failed arbitrary infinite-coproduct integrality route requires
genuine local-finiteness data and must not be retried without it.

General Target M remains open. No indispensable user artifact is missing, and
neither stop marker should be created.

General Target M remains open. No indispensable user artifact is missing,
and neither stop marker should be created.

---

Authoritative checkpoint (2026-08-26, Va3 Lemma 6.2.3 / Va3 3.3.2 EP
assembly): the normal-flat generic-clopen input is now isolated as the narrow
actual-object theorem `NormalFlatGenericClopenExtensionTheorem` (Va3
3.2.1--3.2.3; standard decomposition: Stacks Tags 033N/033M).  It returns only
the disjoint healthy open decomposition and generic range factorizations; no
EP or target conclusion.  Lean now proves closedness of actual coproduct
summand images, extension of a dense generic range factorization, existence
and uniqueness of componentwise extensions, the general coproduct EP theorem
`hasExtensionProperty_sigma_of_normalFlatGenericClopen`, and finally
`componentInducedTargetModel_extensionProperty` using the existing descended
component EP and `targetGenericFibre_dense`.

The first missing source step is the compact-kernel/ambient-Hecke equivariance
needed to map the component-induced compact quotient model to the required
open locus of the constructed target normalization, followed by its pro-etale
factorization equality.  Do not retry arbitrary infinite-coproduct
integrality; this EP proof avoids it by componentwise density and clopen
factorization.

Checks passed: direct `lake env lean` on
`Va3ComponentNormalization.lean`; targeted `lake build` of
`SchemeNormalization`, `CorrectedPreabelianTransferSourceData`,
`Va3ComponentNormalization`, `TargetMSpine`, and `R7Regression` (8080 jobs),
plus `R6Regression` (8073 jobs).  The four new EP declarations audit to only
`propext`, `Classical.choice`, and `Quot.sound`.  General Target M remains
open; no stop marker is created.

---

Authoritative checkpoint (2026-08-26, Va3 Lemma 6.2.3 finite-adelic
compact-kernel factorization): `Va3FiniteAdelicMapCompatibility` now carries
only the actual finite-adelic homomorphism induced by the represented finite
Shimura map, the actual generic Hecke action/equivariance equation, and the
chosen compact open's inclusion in its kernel (Va3 3.2.3(1), 3.3.2, proof of
6.2.3).  The healthy-test restriction used for ambient EP remains the narrow
Va3 3.2.2(4)/3.2.3.3 actual-object input; neither boundary contains an open
locus, normalization, EP, or ICM conclusion.

Lean proves compact invariance first on the selected generic component and
then integrally by EP uniqueness.  The actual quotient universal property
constructs the selected and all Hecke-translated compact-quotient maps to
`M_{O_(v₂)}`.  Their coproduct
`componentInducedCompactQuotientToAmbient` satisfies the proved equality
`componentInducedCompactQuotientProjection ≫
componentInducedCompactQuotientToAmbient = componentInducedToAmbient`; the
left factor was already proved globally pro-etale.

The exact first missing source step is to identify the generic fibre of
`componentInducedToAmbient` with
`D.targetGenericToBaseChange D.targetGenericFunctoriality` through
`componentInducedTargetGenericIso`.  After that, formalize the
strict-henselian connected-component/local-isomorphism consequence in the
last sentence of Va3 6.2.3 to prove the quotient-to-ambient morphism is an
open immersion; its image is then the required open locus.  Do not add this
open-immersion conclusion to the finite-adelic compatibility carrier.

Checks passed: direct Lean checking of `Va3ComponentNormalization.lean`;
targeted build of `Va3ComponentNormalization`, `TargetMSpine`,
`R6Regression`, and `R7Regression` (8081 jobs); `git diff --check`; and axiom
audits of compact invariance, the quotient map, and the global factorization,
all reporting only `propext`, `Classical.choice`, and `Quot.sound`.  The failed
attempt to use `A.targetHealthyBaseChange.restrict` is worth retaining: that
theorem concerns the finite Galois map `E.base`, not the arithmetic map
`D.arithmeticBaseMap`, so the latter's exact healthy-restriction theorem must
remain explicit.  General Target M remains open; no stop marker is created.

---

## Invocation checkpoint — Va3 6.2.3 component-induced generic compatibility (2026-08-26)

Exact source passage: Va3 Lemma 6.2.3, especially lines 4712--4714 after
effective Galois descent and the reduction to Va3 3.3.2; this is the generic
compatibility needed before the final strict-henselian component statement.

Mathematical statement actually proved: generic Hecke equivariance for the
represented finite Shimura map descends through the actual generic-fibre
projection to the unique integral ambient action.  Componentwise application
of that equality and the already proved selected-component comparison gives
`componentInducedTargetGenericIso_toAmbient`: through
`componentInducedTargetGenericIso`, the generic fibre of the actual assembled
map `componentInducedToAmbient` is exactly
`D.targetGenericToBaseChange D.targetGenericFunctoriality`.  No open locus,
normalization, EP, or ICM conclusion is assumed.

Deliberately external cited theorems are unchanged: the canonical component
comparison is Va3 3.2.14--3.2.15 / Deligne `[De1, 1.15]`; the finite-adelic
Hecke action and component transitivity are the narrow canonical-Shimura
boundary from Va3 3.2.3(1) and 3.3.2.

Exact first missing source step: formalize the actual strict-henselian
connected-component/local-isomorphism consequence in the last sentence of
Va3 6.2.3, then use it to prove that
`componentInducedCompactQuotientToAmbient` is an open immersion.  Its image is
the required open locus through which the already constructed target
normalization factors.

Checks passed: direct `lake env lean` on
`Va3ComponentNormalization.lean`; targeted `lake build` of
`SchemeNormalization`, `CorrectedPreabelianTransferSourceData`,
`Va3ComponentNormalization`, `TargetMSpine`, `R6Regression`, and
`R7Regression` (8081 jobs); `git diff --check`; and axiom audits of both new
declarations, reporting only `propext`, `Classical.choice`, and `Quot.sound`.
The failed direct rewrites through the coproduct are worth retaining: the
proof must first use the explicit `sigmaPullbackIso` and check the equality on
each summand before applying Hecke equivariance.  General Target M remains
open; no stop marker is created.

---

## Invocation checkpoint — Va3 6.2.3 strict-henselian componentwise open locus (2026-08-26)

Exact source passage: Va3 Lemma 6.2.3 lines 4709--4714, especially the last
sentence comparing connected components after extension to the common strict
henselization, together with Va3 Remarks 3.2.14--3.2.15 and Lemma 3.3.2.

Mathematical statement actually proved: the actual assembled compact-quotient
map is a morphism over `Spec O_(v₂)`.  The new source-shaped carrier
`Va3StrictHenselianCompactQuotientComponentComparison` consists only of
genuine connected components of the actual strict-henselian base changes,
actual isomorphisms along that actual morphism, source-component coverage, and
target-component disjointness.  From these data Lean proves that the
strict-henselian scalar extension is an open immersion; faithful-flat descent
then proves
`componentInducedCompactQuotientToAmbient_isOpenImmersion`.  The carrier does
not contain that conclusion or any normalization, EP, or ICM conclusion.

Deliberately external cited inputs: `[Mi3, 4.7]` remains the source citation
for etaleness of the local reflex-prime maps; EGA IV, Section 18.8 remains the
boundary for existence, faithful flatness, and base-change properties of the
common strict henselization; canonical Shimura-component identification
remains Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne `[De1, 1.15]`.

Exact first missing source step: construct the displayed strict-henselian
component comparison from the existing Va3 3.2.14--3.2.15 component data.
Then assemble the canonical isomorphism from the full target normalization to
the component-induced target model and compose it with the already pro-etale
compact-quotient projection to obtain the required factorization through the
new ambient open locus.

Checks passed: rebuilt `CorrectedPreabelianTransferSourceData`; direct
`lake env lean` and targeted `lake build` for
`Va3ComponentNormalization`; and one downstream build of
`Va3ComponentNormalization`, `TargetMSpine`, `R6Regression`,
`R6ProEtaleRegression`, and `R7Regression` (8165 jobs).  Both focused axiom
prints report only `propext`, `Classical.choice`, and `Quot.sound`; the changed
production files contain no `sorry`, `admit`, `sorryAx`, custom `axiom`,
`unsafe`, or `implemented_by`.

Failed Lean approaches worth retaining: after changing the strict-henselian
carrier, the focused module must not be interpreted before rebuilding its
dependency `.olean`; the resulting missing flat/surjective instances were
stale-artifact failures.  For the quotient equation use the generated
reassociated projection lemma directly.  In `Set.disjoint_left`, the common
point is implicit, so passing it explicitly over-applies the theorem.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker is created.

## Invocation checkpoint — Va3 6.2.3 finite-Galois factor inside the common strict henselization (2026-08-26)

Exact source passage: Va3 Lemma 6.2.3 lines 4712--4714, especially the finite
Galois reflex extension used for effective descent and the last sentence over
the common strict henselization, together with Va3 3.2.14--3.2.15.

Mathematical statement actually proved: the strict-henselian component
carrier is corrected to use an independent family of actual
strict-henselian connected components, since generic Hecke components can
split after scalar extension.  The new source-shaped
`Va3FiniteGaloisBase.StrictHenselizationFactorization` is the actual chosen
local factor of the finite Galois base inside the common strict
henselization, with exact base and generic triangle equations.  Lean derives
the corresponding source-base triangles and proves by pullback pasting that
the iterated source-model base change is canonically isomorphic to the direct
strict-henselian source model, including both projection and structure-map
compatibilities.  No component comparison, open immersion, normalization,
EP, or ICM conclusion is assumed.

Deliberately external cited inputs are unchanged: `[Mi3, 4.7]` for local
reflex-prime etaleness; EGA IV, Section 18.8 for the common strict
henselization and selection of its finite etale local factor; Va3
3.2.14--3.2.15 / Deligne `[De1, 1.15]` for canonical Shimura-component
identification.

Exact first missing source step: base change the selected finite-Galois source
component and `Q.baseChangeIso` along the new factor, represent the actual
connected components produced after scalar extension, and use
`sourceModelIso` to assemble
`Va3StrictHenselianCompactQuotientComponentComparison`.  Then consume the
already proved open-immersion descent theorem and compare the full target
normalization with the component-induced model.

Checks passed: direct `lake env lean` and targeted `lake build` for
`CorrectedPreabelianTransferSourceData`; targeted build of
`Va3ComponentNormalization`; `git diff --check`; a focused axiom audit of all
five new triangle/base-change declarations, reporting only `propext`,
`Classical.choice`, and `Quot.sound`; and a scan of the changed production
modules finding no `sorry`, `admit`, `sorryAx`, custom `axiom`, `unsafe`, or
`implemented_by`.  The downstream `TargetMSpine`, R6, and R7 builds are run
after this ledger append.

Failed approaches worth retaining: indexing strict-henselian components by
`H.OrbitComponent` silently assumes geometric connectedness not supplied by
Va3; use the actual post-base-change component family.  The iterated source
base-change diagram is horizontal pullback pasting (`paste_horiz`), not
vertical pasting.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker is created.

---

## Invocation checkpoint — Va3 6.2.3 strict-base change of Mumford's descended component (2026-08-26)

Exact source passage: Va3 Lemma 6.2.3 lines 4712--4714, from effective
Galois descent through the last comparison over
`O_(v₂)^sh = O_(v₁)^sh`, with Va3 3.2.14--3.2.15.

Mathematical statement actually proved: the selected finite-Galois source
component is scalar-extended through the actual chosen strict-henselian
factor and maps by an actual open-and-closed immersion to the direct strict
base change of the full source model.  Direct and iterated strict base changes
of Mumford's descended component are canonically isomorphic by horizontal
pullback pasting.  Base-changing `Q.baseChangeIso` and composing with that
pasting isomorphism constructs
`descendedComponentOverStrictIsoSourceComponent`; Lean proves it is over the
common strict base and recovers the actual quotient projection.  No
connectedness after scalar extension, ambient open immersion, normalization,
EP, or ICM conclusion is assumed.

Deliberately external cited inputs remain `[Mi3, 4.7]` for reflex-prime
etaleness, EGA IV Section 18.8 for the common strict henselization and chosen
finite-etale local factor, Mumford `[Mu1, Ch. III, Section 12, Thm. 1]` for
effective Galois descent, and Va3 3.2.14--3.2.15 / Deligne `[De1, 1.15]` for
canonical Shimura-component identification.

Exact first missing source step: represent the independent family of actual
connected components covering `sourceComponentOverStrict`, transport it
through the proved strict comparison and the compact quotient, and assemble
`Va3StrictHenselianCompactQuotientComponentComparison` along the actual
quotient-to-ambient map.  Scalar extension may split the selected component,
so it must not be treated as geometrically connected.

Checks passed: direct `lake env lean` on `Va3ComponentNormalization.lean`;
targeted `lake build` of `Va3ComponentNormalization`, `TargetMSpine`,
`R6Regression`, `R6ProEtaleRegression`, and `R7Regression` (8165 jobs);
`git diff --check`; focused axiom prints for both strict-comparison equations,
reporting only `propext`, `Classical.choice`, and `Quot.sound`; and a scan of
the changed production modules finding no `sorry`, `admit`, `sorryAx`, custom
`axiom`, `unsafe`, or `implemented_by`.

Failed approaches worth retaining: do not index these strict components by
generic Hecke-orbit components or assume the scalar-extended selected
component remains connected.  The needed comparison is obtained by first
base-changing Mumford's actual isomorphism and then composing with horizontal
pullback pasting; trying to identify the direct and iterated pullbacks
definitionally loses the required projection equations.

General Target M remains open.  No indispensable user artifact is missing,
and neither stop marker is created.


---

## USER OVERRIDE — GLOBAL AUDIT SUBSYSTEM RETIRED

The user has explicitly retired the repository-wide semantic audit/report
subsystem. This is a binding project constraint.

DO NOT recreate, restore, invoke, or replace any of the following without a
new explicit user request:

- `AUDIT/gate_report.md`, `AUDIT/gate_report.json`, or an equivalent global report;
- `scripts/run_semantic_gates.sh` or an equivalent whole-project semantic harness;
- `RequestProject.Audit.Registry` or an equivalent global endpoint registry used
  to force repository-wide elaboration;
- repository-wide or audit-root `lake build` calls for administrative certification;
- any freshness requirement that blocks mathematical work on a global report.

Required development discipline:

1. proof exploration uses `/private/tmp/*Probe.lean`;
2. ordinary verification uses `lake env lean` on a probe or focused module;
3. a focused named `.olean` build is allowed only when downstream imports genuinely require it;
4. R6/R7 regressions are reserved for the corresponding mathematical milestone;
5. no broad build or global semantic report may run automatically.

Project progress is determined by the mathematical roadmap, source ledger,
TASK_STATE, theorem dependencies, and focused Lean checks. A global audit
artifact is not a milestone and is not a prerequisite for continuing work.

---

## C0 honesty checkpoint — toy naming and local endpoint metadata (2026-08-26)

**Authoritative roadmap revision:** Revision 3.2 was read in full.

**Gate freshness:** the former whole-project gate report is stale and is not
current evidence.  Its refresh is deferred to K/M1 closure as directed; no
global report, global endpoint registry, semantic-gate harness, audit-root
build, or repository-wide build was recreated or run in this C0 cycle.

**Current phase and mathematical scope:** C0 only.  The current R6/K milestone
and source frontier are unchanged; this checkpoint proves no new mathematics.

**Metadata cleanup:** the zero-dimensional represented theorem and its input
are now `trivialRepresentedTransferProbe` and
`trivialRepresentedTransferProbeInput`.  Their names contain no target/phase
claim, their docstrings identify the trivial affine group over `ℚ` and the
zero-dimensional zero symplectic space, and the theorem is declaration-locally
classified `@[moonenv_toy_instance]`.  It is not a public endpoint and remains
non-gating for README Target M.

The two source-faithful quotient-indexed endpoints are now registered at their
declaration sites, without a global aggregator:

* `CorrectedAE3Global.QuotientIndexedReduced.vasiu_corrected_AE3_reductive_closure_quotientIndexed`
  is a public blueprint endpoint with a checked-paraphrase source record for
  Vasiu, `math/0307098`, §4.3.6(3);
* `CorrectedAE3Global.QuotientIndexedReduced.moonen_claim_5_9_2_corrected_quotientIndexed`
  is a public blueprint endpoint with a `primary text unavailable` source
  record for Moonen §5, Claim 5.9.2.

Blueprint is the honest classification because the endpoint path still accepts
caller-selected reductivity predicates and a typed strict-henselian descent
boundary.  No A/B/C dependency was added.

**Boundary metrics (lexical C0 census, before → after):**

* `B_SEM`: `13 → 13`;
* `B_SRC`: `0 → 0` (the source ledger remains authoritative beyond this
  lexical alarm count);
* `B_ORACLE`: `2 → 2`, namely
  `Va3Lemma623TransferTheorem.apply_theorem` and
  `TargetMSpineInput.transfer`;
* `B_TOY`: `2 → 0`, removing the misleading theorem name and docstring flags.

Existing separating witnesses remain `vasiuProEtaleCover_not_trivial` and
`not_isReductive_additiveGroup`; no new predicate was introduced in C0.

**Checks passed:** direct `lake env lean` on
`AE3QuotientIndexedGlobalAmalgamation.lean` and `TargetMSpine.lean`; focused
axiom prints for both registered quotient-indexed endpoints reporting only
`propext`, `Classical.choice`, and `Quot.sound`; the C0 static naming and
metadata scan; `python3 .codex-runs/boundary_metrics.py .`;
`bash .codex-runs/invariants.sh . .codex-runs`; the repository-wide
comment/string-aware source hygiene scan over 596 intended Lean files, finding
no genuine `sorry`, `admit`, custom `axiom`, `unsafe`, `native_decide`, or
`implemented_by`; and `git diff --check`.

**First remaining dependency:** unchanged from the preceding K checkpoint:
represent the actual connected components covering
`sourceComponentOverStrict`, transport them through the strict comparison and
compact quotient, and assemble
`Va3StrictHenselianCompactQuotientComponentComparison`.

No fresh `.olean` was required, so `.codex-runs/FOCUSED_BUILD_REQUEST` was not
created.

---

## K checkpoint — strict-component representability prerequisite (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Gate freshness:** the retired global report remains stale and was neither
recreated nor invoked.  No audit-root or repository-wide build ran.

**Current R-phase / K substep:** R6, milestone 3.6.  Substeps 3.3--3.5 retain
their preceding asserted status; no frozen substep is marked closed here.

**Exact source paragraph:** Va3 Lemma 6.2.3, lines 4709--4714, with Va3
3.2.14--3.2.15 for component identification.  The standard prerequisite is
Stacks Project Tag `07QL`, Lemma 15.46.3 (strict henselization preserves
Noetherianity); the topological construction follows Tag `04MF` (locally
Noetherian spaces are locally connected).

**Theorem actually proved:** in
`/private/tmp/Va3StrictComponentProbe2.lean`, Lean proves that a Noetherian
space is locally connected, that a locally Noetherian scheme is locally
connected, and that its connected components are represented by actual
open-and-closed subschemes forming a covering pairwise-disjoint family.
Production now records only the prerequisite
`Va3CommonStrictHenselization.noetherian : IsNoetherianRing carrier`; the
component-family lemmas remain in the passing probe until the dependency
`.olean` is refreshed.

**A/B/C classification:** the component comparison is **A** (Vasiu's own
last part of Lemma 6.2.3).  Noetherianity of the actual strict henselization
is the smallest **B_SRC** statement, cited exactly to Tag `07QL`; it has no
downstream conclusion-shaped field.  The Lean derivation from local
Noetherianity to represented components is internal, following Tag `04MF`.

**Boundary metrics:** `B_SEM 13 → 13`; the lexical `B_SRC` alarm remains
`0 → 0`, while the authoritative source ledger adds one narrowly typed
B_SRC prerequisite; `B_ORACLE 2 → 2`; `B_TOY 0 → 0`.

**Separating witness:** unchanged (`vasiuProEtaleCover_not_trivial` and
`not_isReductive_additiveGroup`); this cycle introduced no new predicate
requiring a witness.

**Checks run:** direct `lake env lean` on
`/private/tmp/Va3StrictComponentProbe2.lean` and on
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`.
The focused production check passed with only pre-existing linter warnings
and standard axiom prints.  No downstream build or R6/R7 regression ran.

**First remaining dependency:** refresh exactly the
`CorrectedPreabelianTransferSourceData` `.olean`; then merge the passing
generic component-family construction into `Va3ComponentNormalization` and
transport it through `descendedComponentOverStrictIsoSourceComponent` and
the compact quotient to construct
`Va3StrictHenselianCompactQuotientComponentComparison`.

**Failed approach worth retaining:** a connected component of the selected
generic Hecke orbit cannot index the strict family, because scalar extension
can split it.  The correct index is the quotient type of actual topological
connected components after strict base change.

---

## K checkpoint — represented strict-source family transported to the descended component (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Current R-phase / K substep:** R6, milestone 3.6.  Frozen substeps 3.3--3.5
retain their preceding asserted status, and 3.6 is not yet closed.

**A/B/C classification:** the strict-henselian component comparison is Rule
**A** (Va3 Lemma 6.2.3, lines 4709--4714).  Noetherianity of the common strict
henselization remains the already recorded smallest Rule **B_SRC** input
(Stacks Project Tag `07QL`, Lemma 15.46.3).  Representability from local
connectedness is an internal Lean deduction following Tag `04MF`; no Rule
**C** source gap was added.

**Mathematics proved:** `Va3ComponentNormalization.lean` now contains the
passing generic construction from `/private/tmp/Va3StrictComponentProbe2.lean`:
Noetherian spaces are locally connected, locally Noetherian schemes are
locally connected, and actual connected components are represented by
open-and-closed subschemes forming a covering pairwise-disjoint family.
Represented components and their covering property transport through scheme
isomorphisms.  Smooth base change proves
`sourceComponentOverStrict_isLocallyNoetherian`, hence the actual family
`sourceComponentOverStrictComponents` covers `sourceComponentOverStrict`.
The family is then transported through
`descendedComponentOverStrictIsoSourceComponent` to the covering family
`descendedComponentOverStrictComponents` on Mumford's descended component
over the common strict base.

**Source check:** Va3 Remark 3.2.15 explicitly states the compact-level
open-and-closed canonical component relation for every compact open quotient;
the final sentence of Lemma 6.2.3 calls the strict connected-component result
trivial.  An arbitrary pro-etale cover does not imply componentwise
isomorphism, so the next proof must use that actual canonical-Shimura
component relation rather than manufacture it from the abstract pro-etale
predicate or add it as a conclusion-shaped field.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC` retains the
narrow strict-henselization Noetherianity prerequisite; `B_ORACLE 2 → 2`
(`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.

**Checks passed:** `lake env lean /private/tmp/Va3StrictFamilyProbe.lean` and
direct `lake env lean RequestProject/Conditional/Va3ComponentNormalization.lean`.
The focused module's printed consequences depend only on `propext`,
`Classical.choice`, and `Quot.sound`.  No R6/R7 regression, audit-root build,
repository-wide build, or retired semantic-gate harness ran.

**Exact first missing source step:** after refreshing only the focused
`Va3ComponentNormalization` `.olean`, formalize Va3 Remark 3.2.15's
compact-level canonical component relation on the represented descended
family, transport it through the actual compact quotient to actual ambient
strict components, and assemble
`Va3StrictHenselianCompactQuotientComponentComparison`.  Do not add a field
that directly asserts that final comparison or open immersion.

---

## K checkpoint — represented compact-level strict components (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Current R-phase / K substep:** R6, milestone 3.6.  Frozen substeps 3.3--3.5
retain their preceding asserted status and none is newly marked closed.

**Exact source paragraph:** Va3 Remark 3.2.15, especially its compact-open
quotient sentence, and Lemma 6.2.3, lines 4709--4714.  Remark 3.2.15 assumes
that both integral canonical models already exist; the last sentence of
Lemma 6.2.3 calls the strict component comparison trivial only after the
existence argument.  Using the finished compact-level open-and-closed
conclusion to prove the target open locus here would therefore be circular.

**Theorem actually proved:**
`compactQuotientModelOverStrict_isLocallyNoetherian` proves that the actual
component-induced compact quotient over the common strict henselization is
locally Noetherian, using its already proved smoothness and Noetherianity of
the strict base.  Hence
`compactQuotientModelOverStrict_locallyConnectedSpace` and
`compactQuotientModelOverStrictComponents` construct its genuine represented
connected components.  The family covers the entire strict-base change and
has pairwise-disjoint ranges.  This is the actual compact-level source family
needed by the comparison; no connectivity was inferred through the
pro-etale projection.

**A/B/C classification:** the outstanding canonical compact-level component
relation is Rule **A** (Va3 3.2.14--3.2.15 and Lemma 6.2.3).  The new proved
family construction is internal Lean mathematics using the already recorded
narrow Rule **B_SRC** Noetherianity input (Stacks Tag `07QL`); no new Rule B
or Rule C dependency was added.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC` retains the
single narrow strict-henselization Noetherianity prerequisite; lexical
`B_SRC 0 → 0`; `B_ORACLE 2 → 2`
(`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.

**Checks passed:** `lake env lean
/private/tmp/Va3CompactStrictComponentsProbe.lean`; direct `lake env lean
RequestProject/Conditional/Va3ComponentNormalization.lean`; boundary metrics;
and `git diff --check`.  The focused module reports only `propext`,
`Classical.choice`, and `Quot.sound` for its existing printed consequences.
No R6/R7 regression, audit-root build, repository-wide build, or retired
semantic-gate harness ran.

**Exact first missing source step:** refresh only the focused
`Va3ComponentNormalization` `.olean`; then construct the represented ambient
strict components and prove the Rule-A canonical assignment identifying each
actual compact-level source component with its actual ambient component along
`strictHenselianCompactQuotientToAmbient`.  Assemble
`Va3StrictHenselianCompactQuotientComponentComparison` from those derived
families without adding a field asserting the final comparison or open
immersion.

**Failed approach worth retaining:** do not transport connectedness through
an arbitrary pro-etale quotient, and do not use Remark 3.2.15's final
open-and-closed conclusion before target-ICM existence.  The compact quotient
has its own genuine represented component family directly from smoothness
over the Noetherian strict base.

---

## K checkpoint — represented ambient strict components (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Gate freshness:** the retired global report remains stale and was neither
recreated nor invoked.  No audit-root or repository-wide build ran.

**Current R-phase / K substep:** R6, milestone 3.6.  Frozen substeps 3.3--3.5
retain their preceding asserted status, and 3.6 is not yet closed.

**Exact source paragraph:** Va3 Lemma 6.2.3, lines 4709--4714, especially the
reverse-direction construction in line 4712 and the final strict-henselian
component sentence in line 4714.  Va3 Remark 3.2.15, lines 2013--2015, was
checked directly: its open-and-closed compact-level conclusion assumes that
both integral canonical models already exist and is therefore unavailable as
an oracle during target construction.

**Theorem actually proved:** `Va3ComponentNormalization.lean` now defines
`ambientModelOverStrict`, proves it locally Noetherian and locally connected
from the already proved ambient smoothness over the Noetherian common strict
base, and constructs `ambientModelOverStrictComponents`.  The represented
ambient components cover the full strict-base-changed ambient model and have
pairwise-disjoint ranges.  No component comparison, open immersion,
normalization, EP, or target-ICM conclusion is assumed.

**A/B/C classification:** no new source dependency was added.  The ambient
family is an internal Lean deduction using the already recorded narrow Rule
**B_SRC** Noetherianity input (Stacks Project Tag `07QL`).  The next
component assignment and its isomorphisms are Rule **A**, from Va3 3.2.14--
3.2.15 and Lemma 6.2.3, lines 4712--4714; they must be proved rather than
stored as a conclusion-shaped caller field.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC` retains the
single narrow strict-henselization Noetherianity prerequisite; lexical
`B_SRC 0 → 0`; `B_ORACLE 2 → 2`
(`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.

**Separating witness:** unchanged (`vasiuProEtaleCover_not_trivial` and
`not_isReductive_additiveGroup`); no predicate was introduced.

**Checks passed:** `lake env lean
/private/tmp/Va3AmbientStrictComponentsProbe.lean`; direct `lake env lean
RequestProject/Conditional/Va3ComponentNormalization.lean`.  The focused
module reports only `propext`, `Classical.choice`, and `Quot.sound` for its
existing printed consequences.  No R6/R7 regression, audit-root build,
repository-wide build, or retired semantic-gate harness ran.

**Exact first missing source step:** after refreshing only the focused
`Va3ComponentNormalization` `.olean`, formalize the Rule-A restriction of
`strictHenselianCompactQuotientToAmbient` to the genuine represented source
and ambient component families, prove the component isomorphisms and
injectivity of the induced component assignment, and assemble
`Va3StrictHenselianCompactQuotientComponentComparison` without adding a
field asserting the final comparison or open immersion.

**Focused-build stop:** the next probe must import the new ambient-family
declarations.  Exactly one focused build request was written; the build was
not run in this invocation.

---

## K checkpoint — canonical strict component restriction (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.  A project-level rescan read
the binding directives, current roadmap, source ledger, Target-M spine, R6
regression, active Va3 modules, git status/history, and Va3 3.2.14--3.2.15 and
Lemma 6.2.3 directly.  The repository-wide audit subsystem remains retired;
its intentional deletions were preserved and no replacement or broad build
was run.

**Current R-phase / K substep:** R6, milestone 3.6.  The three actual strict
component families were already represented.  This cycle removes the
previously arbitrary assignment/restriction part of the outstanding
strict-henselian comparison.

**Mathematics proved:** for every actual scheme morphism between locally
connected schemes, `mappedConnectedComponentIndex` constructs the induced
map on genuine topological connected-component classes.
`representedConnectedComponents_map_range` proves, from continuity and the
maximality of connected components, that each represented source component
maps into the canonically represented target component.
`representedConnectedComponentsMap` is the resulting actual restriction and
`representedConnectedComponentsMap_comp` proves its literal ambient
commuting equation.  Applied to
`strictHenselianCompactQuotientToAmbient`, this constructs the canonical
`strictHenselianCompactQuotientComponentIndexMap` and the actual restriction
`strictHenselianCompactQuotientComponentMap` on every genuine compact-level
strict component.  Finally,
`strictHenselianCompactQuotientComponentComparison_of_maps` proves that the
full existing comparison object follows internally once those canonical
restrictions are isomorphisms and the induced component-index map is
injective.  Source coverage, target components, target disjointness, and all
commuting equations are no longer source-selected data.

**A/B/C classification:** no new boundary was added.  The only remaining
facts are Rule **A**, namely the compact-level canonical Shimura component
content of Va3 3.2.14--3.2.15 and Lemma 6.2.3: (1) every canonical strict
restriction above is an isomorphism, and (2) the induced map on strict
connected-component classes is injective.  Existing
`Va3FiniteAdelicMapCompatibility.compactOpen_mem_ker` proves descent of the
ambient map but only states `H₀ ⊆ ker`; it cannot imply either remaining
fact because residual fibres may remain after quotienting.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC` is unchanged;
`B_ORACLE 2 → 2` (`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.  No predicate or source
oracle was introduced.

**Checks passed:** PROBE PASSES for
`/private/tmp/Va3StrictComponentMapProbe.lean`; PRODUCTION SOURCE CHECK PASSES
for `RequestProject/Conditional/Va3ComponentNormalization.lean`; focused
MODULE BUILD / `.olean` REFRESH PASSES for
`RequestProject.Conditional.Va3ComponentNormalization` (8073 jobs, 33s).
`git diff --check` passes and the focused source contains no `sorry`, `admit`,
custom `axiom`, `unsafe`, or `implemented_by`.  No R6/R7 downstream
regression, audit-root build, repository-wide build, or retired semantic
audit ran.

**Failed approaches worth retaining:** do not infer the component
isomorphisms from pro-etaleness of the quotient projection; an arbitrary
pro-etale quotient does not identify its target with an ambient connected
component.  Do not infer them from `H₀ ⊆ ker`; inclusion gives
factorization but not effectiveness or injectivity of the quotient.  The
global-normalization shortcut also remains blocked at the same point: an
arbitrary infinite coproduct of integral component maps is not automatically
integral/quasi-compact.  The direct global-ICM assembly has one further honest
gap, surjectivity of the component-induced structure morphism; smoothness,
generic-fibre identification, and EP alone do not imply it in the abstract
healthy-test interface.

**Exact next mathematical action:** formalize the compact-level generic
closed-embedding/effective-kernel consequence of Va3 Remark 3.2.14 (the
`Z_(p)` form of Deligne `[De1, 1.15]`) for the already constructed categorical
quotient, and use Va3 Remark 3.2.15 / Lemma 6.2.3 to prove
`IsIso (strictHenselianCompactQuotientComponentMap ... c)` and injectivity of
`strictHenselianCompactQuotientComponentIndexMap`.  Feed those two theorems
to `strictHenselianCompactQuotientComponentComparison_of_maps`, descend the
already proved open immersion, and then close global normalization/ICM
assembly and the general transfer theorem.

General Target M remains open.  No indispensable user artifact is missing,
and neither `.codex-runs/TARGET_M_COMPLETE` nor `.codex-runs/NEEDS_USER` is
created.

---

## K checkpoint — global induced model equals target normalization (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Gate freshness:** the repository-wide audit/report subsystem remains
retired and stale.  No audit-root or repository-wide build, retired semantic
gate script, or R6/R7 regression ran.

**Current R-phase / K substep:** R6, milestone 3.3 is now complete.  The
constructed global Hecke/component-induced model is identified with the
actual target relative normalization.  Milestone 3.6's strict comparison
remains complete from the preceding checkpoint.  The live frontier is 3.4--
3.5: transport the already proved ICM and pro-etale compact-quotient
structures across the new normalization isomorphism.

**Exact source paragraph:** Va3 2.9 (the warning that the infinite-level
morphism is not finite but pro-finite), Va3 3.2.2(1)'s projective-limit
description, Va3 3.2.14--3.2.15, and Lemma 6.2.3 lines 4709--4714.

**Theorem actually proved:** `Va3CompactQuotientProFinite` records only the
source's missing pro-finite consequence
`IsIntegralHom R.quotient.proj` on the already constructed actual compact
quotient.  Lean proves integrality of the component-induced pullback
projection and then, using the already proved Va3 3.2.15 closed immersion,
`componentInducedToAmbient_integral`.  The full target generic variety maps
to the component-induced model through
`componentInducedGenericToModel`; its factorization through the canonical
target generic morphism is proved.  Smoothness proves this global model is
normal in that generic fibre.  Relative-normalization universality constructs
`targetNormalizationToComponentInduced`, proves
`targetNormalizationToComponentInduced_isIso`, and packages the actual
identification `targetNormalizationComponentInducedIso`.

**A/B/C classification:** the pro-finite clause is Rule **A**, explicitly
stated by Va3.  The current generic `VasiuProEtaleCoverData` retains the etale
tower and its limit but omits finiteness of the levels, so the smallest exact
actual-object clause is retained rather than beginning a broad carrier
rewrite.  All global integrality and normalization comparison results are
internal Lean deductions.  No Rule C gap was added.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC 5 → 6` (the new
narrow source clause is pro-finite integrality only); `B_ORACLE 2 → 2`
(`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.

**Separating witness:** unchanged (`vasiuProEtaleCover_not_trivial` and
`not_isReductive_additiveGroup`); no new characteristic predicate was
introduced.

**Checks passed:** `lake env lean
/private/tmp/Va3GlobalNormalizationProbe.lean`; direct `lake env lean
RequestProject/Conditional/Va3ComponentNormalization.lean`.  The focused
production check reports only three pre-existing `unnecessarySimpa` linter
warnings and the standard `propext`, `Classical.choice`, and `Quot.sound`
dependencies for its existing printed consequences.  No broad build or audit
ran.

**Failed approach worth retaining:** do not prove global integrality by
source-local gluing over the Hecke coproduct; an arbitrary infinite coproduct
of integral maps is not integral.  The correct proof factors through the
actual compact quotient: pro-finite projection followed by the already proved
closed immersion.  Also do not infer integrality from the present generic
`IsVasiuProEtaleCover` predicate alone, because its carrier records etale but
not finite level maps.

**Exact next mathematical action:** refresh only
`RequestProject.Conditional.Va3ComponentNormalization`; then define the
target-normalization compact-quotient projection by precomposing
`componentInducedCompactQuotientProjection` with
`targetNormalizationComponentInducedIso.hom`.  Transport the existing Vasiu
pro-etale cover and `componentInducedTargetModel_isICM` across this isomorphism,
prove the ambient factorization, and close frozen substeps 3.4 and 3.5 before
assembling the general transfer theorem.

**Focused-build stop:** the next probe must import the new production
normalization declarations.  Exactly one focused build request is written;
the build is not run in this invocation.

General Target M remains open.  No completion marker is created.

---

## Invocation checkpoint — transfer kernel complete; R1A matrix model started (2026-08-26, newest authoritative)

**Roadmap / phase:** Revision 3.2.  R6 Milestones 1--4 are complete.  The
public transfer cone no longer accepts a conclusion-shaped theorem.  Work has
moved to R1A, the first actual-semantics dependency for M0-T/M1.

**Mathematics proved:** the canonical normalization isomorphism now commutes
with the ambient target-prime morphism.  Precomposing the component-induced
compact-quotient projection constructs
`targetNormalizationCompactQuotientProjection`; Lean proves that it is a
Vasiu pro-etale cover and that its composite with the compact open-and-closed
locus is the constructed target normalization morphism.  The inverse
normalization isomorphism respects arithmetic structure morphisms, so
`targetNormalizationModel_isICM` transports the already proved global ICM
structure to the actual target normalization.

`va3Lemma623TransferTheorem` assembles the full Va3 Lemma 6.2.3 conclusion
from the source-shaped component/descent inputs.  `Va3Lemma623SourceData`
packages only those constructed objects and narrow cited source clauses and
derives the transfer theorem internally.  `TargetMSpineInput.transfer` and
`ActualTargetMSpineInput.transfer` were removed; both now carry `sourceData`,
and `targetMSpine` invokes `sourceData.toTransferTheorem`.  The obsolete
zero-dimensional Target-M-spine probe was removed; the represented
anti-vacuity endpoint remains outside the public source-complete spine.

The first R1A prerequisite is also proved in the passing scratch probe and
merged into `RequestProject/Vasiu/DeligneTorusMatrix.lean`: the real matrix
of multiplication by `z : C` has determinant `normSq z`, multiplication of
complex numbers becomes matrix multiplication, and complex units embed
faithfully into the real points of the represented `GL_2`.  The image of `i`
is a concrete nonidentity represented point.

**A/B/C classification:** no new source boundary was introduced by the
normalization transport or transfer assembly; they are internal deductions.
The R1A matrix calculation is internal algebra.  Existing authoritative
`B_SRC = 6` remains unchanged.

**Boundary metrics:** `B_SEM 13 → 13`; `B_SRC 6 → 6`; transfer-cone
`B_ORACLE 2 → 0`; public-spine `B_TOY 0 → 0`.  The legacy structure
`Va3Lemma623TransferTheorem` remains as a derived result type and for the
separate represented anti-vacuity example, but it is no longer caller data on
the public spine.

**Checks passed:** PROBE PASSES for
`/private/tmp/Va3NormalizationTransportProbe.lean`,
`/private/tmp/Va3TransferConstructorProbe.lean`,
`/private/tmp/TargetMSpineSourceProbe.lean`, and
`/private/tmp/DeligneTorusMatrixProbe.lean`.  PRODUCTION SOURCE CHECK PASSES
for the normalization transport block and for
`RequestProject/Vasiu/TargetMSpine.lean`.  Focused MODULE BUILD / `.olean`
REFRESH PASSES for `RequestProject.Conditional.Va3ComponentNormalization`
and `RequestProject.Vasiu.TargetMSpine`.  Focused R6 and R7 regression source
checks pass.  The direct production check of the newly merged R1A matrix
module was interrupted and is not claimed.  No repository-wide build or
retired audit subsystem ran.

**Failed approaches worth retaining:** do not use an arbitrary infinite
coproduct to prove integrality; factor through the actual pro-finite compact
quotient.  Do not infer integral open-and-closed continuation from the
generic map without Va3 Remark 3.2.15 and its two ICM prerequisites.  Do not
retain a proved transfer theorem as caller data after its source-shaped inputs
are available.  For R1A, neither the identity Weil restriction nor the split
quadratic algebra `R × R` is the Deligne torus: the required object is the
nonsplit `Res_{C/R} G_m`.  Pinned Mathlib has no scheme Weil-restriction
construction, so the next proof must use the explicit complex-multiplication
closed subgroup of represented `GL_2`, not a renamed witness interface.

**Exact current theorem/frontier:** construct the represented affine closed
subgroup of `GeneralLinearCoordinate.affineGroup (Fin 2) R` cut out by the
matrix equations `x_00 = x_11` and `x_01 = -x_10`, prove its real points are
exactly the faithful complex-unit image from `DeligneTorusMatrix`, and package
the resulting Hopf algebra as the actual Deligne torus
`Res_{C/R} G_m` with a nontriviality witness.

**Exact next mathematical action:** in a small probe, define the Hopf ideal
of the two matrix-shape relations in `R[GL_2]`; prove comultiplication,
counit, and antipode stability using the explicit `GL_2` coordinate formulas;
then form the closed subgroup and prove the point-image characterization.

General Target M remains open.  No indispensable user artifact is missing,
and neither `.codex-runs/TARGET_M_COMPLETE` nor `.codex-runs/NEEDS_USER` is
created.

---

## K checkpoint — compact-level generic effective-kernel embedding (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Gate freshness:** the repository-wide audit/report subsystem remains
retired and stale.  No audit-root or repository-wide build, retired semantic
gate script, or R6/R7 regression ran.

**Current R-phase / K substep:** R6, milestone 3.6.  Frozen substeps 3.3--3.5
retain their preceding asserted status, and 3.6 is not yet closed.

**Exact source paragraph:** Va3 Remark 3.2.14 (lines 2003--2010), which states
the compact-level closed embedding and identifies its proof as the `Z_(p)`
variant of Deligne `[De1, 1.15]`, together with Remark 3.2.15 and the final
sentence of Lemma 6.2.3 (lines 4709--4714).  Remark 3.2.15's integral
open-and-closed conclusion still cannot be used before both ICMs exist.

**Theorem actually proved:**
`Va3CompactLevelGenericClosedEmbedding` now records only the missing generic
effective-kernel consequence for the already constructed categorical compact
quotient: the generic fibre of
`componentInducedCompactQuotientToAmbient` is an open and closed immersion.
It does not state the integral strict comparison.  Internally,
`representedConnectedComponentsMap_isIso_of_open_closed` proves that an
arbitrary open-and-closed immersion identifies every represented source
component with its canonical target component;
`representedConnectedComponents_map_range_eq_of_open_closed` proves the
corresponding range equality; and
`mappedConnectedComponentIndex_injective_of_open_closed` proves injectivity
on genuine connected-component classes.

**A/B/C classification:** the new generic source assertion is Rule **B**:
Va3 3.2.14 explicitly invokes the Deligne `[De1, 1.15]` argument.  The
remaining integral strict-henselian comparison is Rule **A**, the final part
of Va3 Lemma 6.2.3.  No Rule **C** source gap was added.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC 1 → 2`
(strict-henselization Noetherianity plus the compact-level generic
closed-embedding theorem); lexical `B_SRC 0 → 0`; `B_ORACLE 2 → 2`
(`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.

**Separating witness:** unchanged (`vasiuProEtaleCover_not_trivial` and
`not_isReductive_additiveGroup`); no new characteristic predicate was
introduced.

**Checks passed:** direct `lake env lean` on
`/private/tmp/Va3GenericClosedEmbeddingProbe.lean`, followed by direct
`lake env lean RequestProject/Conditional/Va3ComponentNormalization.lean`.
The focused source check reports only its pre-existing linter warnings and
the standard `propext`, `Classical.choice`, and `Quot.sound` dependencies for
the printed consequences.  No broad build or audit ran.

**First remaining dependency:** refresh only the focused
`RequestProject.Conditional.Va3ComponentNormalization` `.olean`; then
transport the proved generic component isomorphism/injectivity through the
common strict henselization to prove
`IsIso (strictHenselianCompactQuotientComponentMap ... c)` and injectivity of
`strictHenselianCompactQuotientComponentIndexMap`.  Assemble
`Va3StrictHenselianCompactQuotientComponentComparison` only from those
theorems.

**Failed approach worth retaining:** `H₀ ⊆ ker` supplies factorization but
not effectiveness; an arbitrary pro-etale quotient does not identify target
components.  Va3 3.2.15's integral open-and-closed statement assumes both
ICMs and would be circular here.  The generic effective-kernel theorem is
the narrow non-conclusion-shaped source input.

**Focused-build stop:** the next probe must import the new production
declarations.  Exactly one focused build request is written below; the build
is not run in this invocation.

General Target M remains open.  No completion marker is created.

---

## K checkpoint — non-circular Va3 3.2.15 strict comparison (2026-08-26, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.  The project-level rescan
and direct source reread corrected the dependency order: Va3 Remark 3.2.15
assumes both integral canonical models, while Lemma 6.2.3 constructs the
target model before calling its final strict-henselian component comparison
trivial.  A generic open-and-closed map alone therefore cannot be transported
integrally.

**Current R-phase / K substep:** R6, milestone 3.6.  The canonical strict
component comparison is now assembled from an exact Va3 3.2.15 witness with
non-circular ICM prerequisites.  The remaining K frontier moves back to
frozen substeps 3.3--3.5: identify the constructed target normalization with
the pro-etale cover of the compact open-and-closed locus, prove its ICM
structure by transport, and replace `Va3Lemma623TransferTheorem.apply_theorem`.

**Mathematics proved:** `Va3SelectedSourceComponentFaithfulFlatness` isolates
only the faithful-flatness clause of the selected integral component `C''_p`
from Va3 3.2.3(1) and Lemma 6.2.3 line 4712.  From it Lean proves
`descendedComponent_surjective` and
`componentInducedTargetModel_surjective`; together with the already proved
smoothness, full generic-fibre identification, and EP this yields the actual
`componentInducedTargetModel_isICM`.

`Va3ProEtaleExtensionPropertyDescent` records exactly Va3 3.2.3.1(6), because
the current concrete inverse-limit carrier does not expose the local lifting
theorem needed to prove EP descent.  Lean then proves EP and surjectivity of
the actual compact quotient and of its Hecke-induced coproduct, culminating
in `componentInducedCompactQuotientModel_isICM`.  Independently,
`ambientModel_isICM` packages the already proved ambient smoothness,
surjectivity, and EP into the second actual ICM witness.

`Va3Remark3215CompactLevelOpenClosed` is now indexed by those two actual ICM
witnesses, the actual Va3 3.2.14 generic open-and-closed embedding, the actual
compact quotient morphism, and the literal source condition `p ≠ 2`.  It is
therefore not the earlier circular use of Remark 3.2.15.  Base change proves
the strict map open and closed; the generic connected-component lemmas then
prove `IsIso` for every canonical
`strictHenselianCompactQuotientComponentMap` and injectivity of
`strictHenselianCompactQuotientComponentIndexMap`.  Finally,
`strictHenselianCompactQuotientComponentComparison_of_remark3215` constructs
the full actual comparison with no caller-selected families, maps,
isomorphisms, coverage, or disjointness.

**A/B/C classification:** three exact source inputs were exposed, with no
conclusion-shaped transfer oracle: (1) selected-component faithful flatness,
source-specific Rule **A** from Va3 3.2.3(1), 3.3.2, and 6.2.3 line 4712;
(2) pro-etale EP descent, Rule **A/source theorem** Va3 3.2.3.1(6); and
(3) compact-level integral open-and-closed continuation, Rule **A** Va3
Remark 3.2.15, only after both ICM proofs and with `p ≠ 2`.  The preceding
generic embedding remains Rule **B_SRC** Va3 3.2.14 / Deligne `[De1, 1.15]`.
No Rule C gap or new semantic predicate was introduced.

**Boundary metrics:** `B_SEM 13 → 13`; authoritative `B_SRC 2 → 5` (the
three exact clauses above); `B_ORACLE 2 → 2`
(`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.  The new work makes the first
oracle removable after the normalization comparison, but does not remove it
prematurely.

**Checks passed:** focused MODULE BUILD / `.olean` REFRESH PASSES for the
pre-existing generic-embedding checkpoint (8073 jobs, 61s);
`/private/tmp/Va3TargetICMProbe.lean`,
`/private/tmp/Va3CompactQuotientICMProbe.lean`, and
`/private/tmp/Va3AmbientICMProbe.lean` all pass.  The first
`/private/tmp/Va3Remark3215Probe.lean` run exposed only a definitional
`LocallyConnectedSpace` instance mismatch; after stating the raw base-change
carrier instances explicitly, PROBE PASSES.  PRODUCTION SOURCE CHECK PASSES
after each merged block, including the final Remark 3.2.15 chain.  Focused
MODULE BUILD / `.olean` REFRESH PASSES after the target/compact/ambient ICM
block (8073 jobs, 108s); the final source is newer because the checked
Remark 3.2.15 block was merged afterward.  `git diff --check` passes.  No
R6/R7 regression, audit-root build, repository-wide build, or retired audit
harness ran.

**Failed approaches worth retaining:** do not transport generic open/closed
immersions to integral models without a continuation theorem.  Do not invoke
Va3 3.2.15 before both ICMs are proved.  Smoothness plus a nonempty generic
fibre does not by itself make a selected component surjective (a generic-only
open component is the standard counterpattern).  The current
`IsVasiuProEtaleCover` carrier proves surjectivity but does not itself expose
EP descent or integrality of the compact quotient projection.  The earlier
pro-etale, kernel-inclusion, and infinite-coproduct normalization shortcuts
remain invalid.

**Exact next mathematical action:** refresh only
`RequestProject.Conditional.Va3ComponentNormalization`, then construct the
generic factorization
`D.targetGenericShimuraVariety.carrier ⟶
 componentInducedCompactQuotientModel ⟶
 D.baseModelOverTargetPrime.carrier` from
`componentInducedTargetGenericIso_toAmbient` and
`componentInducedCompactQuotient_factorization`.  Use closed-immersion
integrality and relative-normalization universality to construct the actual
map from `D.targetNormalizationModel` to the compact open-and-closed locus.
The closest missing prerequisite is the source-faithful integrality/
normalization property of the actual compact quotient projection; once that
identifies `componentInducedTargetModel` with the constructed target
normalization, transport the existing pro-etale cover and ICM witness, close
the transfer theorem, and remove its oracle field.

General Target M remains open.  No indispensable user artifact is missing,
and neither `.codex-runs/TARGET_M_COMPLETE` nor `.codex-runs/NEEDS_USER` is
created.

---

## Invocation checkpoint — global target normalization identified (2026-08-26, newest authoritative)

**Roadmap / phase:** Revision 3.2; R6 milestone 3.3 is complete.  The strict
comparison of 3.6 remains complete.  The exact next work is 3.4--3.5:
transport the proved ICM and pro-etale compact-quotient structures to the
constructed target normalization.

**Source / A-B-C:** Va3 2.9 explicitly calls the infinite-level morphism
pro-finite; Va3 3.2.2(1) and 3.2.14 describe its finite-level projective-limit
origin.  `Va3CompactQuotientProFinite` retains only the resulting
`IsIntegralHom R.quotient.proj` on the actual quotient because the current
generic pro-etale carrier omits finiteness of its levels.  This is Rule A and
is not conclusion-shaped.  No Rule C gap was added.

**Mathematics proved:**
`componentInducedCompactQuotientProjection_integral` and
`componentInducedToAmbient_integral` obtain global integrality through the
actual compact quotient, avoiding the invalid infinite-coproduct shortcut.
`componentInducedGenericToModel_toAmbient` proves the full target generic
factorization.  Smoothness proves
`componentInducedGenericToModel_isNormalization_id`; normalization
universality then constructs `targetNormalizationToComponentInduced`, proves
`targetNormalizationToComponentInduced_isIso`, and packages
`targetNormalizationComponentInducedIso`.  The global induced model is
therefore the actual target relative normalization.

**Metrics:** `B_SEM 13 → 13`; authoritative `B_SRC 5 → 6`;
`B_ORACLE 2 → 2` (`Va3Lemma623TransferTheorem.apply_theorem` and
`TargetMSpineInput.transfer`); `B_TOY 0 → 0`.

**Checks:** `/private/tmp/Va3GlobalNormalizationProbe.lean` passes; direct
`lake env lean RequestProject/Conditional/Va3ComponentNormalization.lean`
passes with only three pre-existing linter warnings and the standard axioms
reported by its existing print commands.  `git diff --check` is reserved for
the final lightweight check below.  No R6/R7 regression, audit-root build,
repository-wide build, or retired audit script ran.

**Failed approach retained:** an arbitrary infinite coproduct of integral
component maps need not be integral, and the present generic
`IsVasiuProEtaleCover` carrier does not by itself imply integrality because it
stores etaleness but not finiteness of levels.

**Next action / stop:** refresh only
`RequestProject.Conditional.Va3ComponentNormalization`; then precompose the
component-induced compact-quotient projection with
`targetNormalizationComponentInducedIso.hom`, transport its Vasiu pro-etale
cover and `componentInducedTargetModel_isICM`, and prove the ambient
factorization.  Exactly one `.codex-runs/FOCUSED_BUILD_REQUEST` has been
written because the next probe needs the new declarations.  The build was not
run in this invocation.

General Target M remains open.  No completion marker is created.

---

## Invocation checkpoint — K complete; exact R1A frontier (2026-08-26, newest authoritative)

**Mathematical progress:** the target normalization now has the transported
pro-etale compact-locus cover and full ICM structure.  The general
`va3Lemma623TransferTheorem` is proved from `Va3Lemma623SourceData`, and the
public Target-M spine carries that source data rather than either former
`transfer` field.  Focused R6/R7 checks pass, so the transfer cone has
`B_ORACLE = 0`.  The passing R1A probe and new focused production source
`RequestProject/Vasiu/DeligneTorusMatrix.lean` prove the determinant,
multiplicativity, faithfulness, and nontrivial represented-real-point results
for the complex-multiplication embedding `C^x -> GL_2(R)`.

**Exact current theorem/frontier:** construct the represented affine closed
subgroup of `GL_2/R` cut out by `x_00 = x_11` and `x_01 = -x_10`, and prove
that its real points are exactly the complex-unit image.  This is the closest
missing prerequisite for the actual Deligne torus `Res_{C/R} G_m` and hence
for R1B actual Shimura data.

**Failed approaches worth remembering:** the identity Weil restriction and
the split algebra `R × R` are not `Res_{C/R} G_m`; do not replace the
nonsplit Deligne torus with either.  Pinned Mathlib has no scheme Weil
restriction.  Keep the explicit complex-multiplication subgroup route.

**Exact next mathematical action:** in a small probe, define the Hopf ideal
generated by the two matrix-shape relations, prove its comultiplication,
counit, and antipode stability from the existing `GL_2` coordinate formulas,
then package the closed subgroup and its point-image characterization.

**Checks/status:** the new R1A production source check was interrupted and is
not claimed.  No broad build or retired audit ran.  `B_SEM = 13`,
`B_SRC = 6`, transfer-cone `B_ORACLE = 0`, public-spine `B_TOY = 0`.
General Target M remains open; no completion or user-needed marker exists.

---

## Invocation checkpoint — actual modular-curve datum; R1C adjoint frontier (2026-08-26, newest authoritative)

**Mathematical progress.**  R1A is complete for the intended concrete object.
`DeligneTorusHopfIdeal.lean` constructs the represented closed subgroup of
`GL₂/ℝ` cut out by `x₀₀ = x₁₁` and `x₀₁ = -x₁₀`, proves that its real points
are exactly the complex-multiplication image, and supplies the nontrivial
imaginary point.  Thus the object is the nonsplit Deligne torus rather than a
split or identity Weil-restriction surrogate.

The concrete `g = 1` R1B edge is also closed.  `GL2SplitReductive.lean` gives
the actual split diagonal torus, upper and lower roots, their weights and
big-cell generation, hence reductivity of `GL₂/ℚ`.  The actual Deligne
morphism in `ModularCurveHodgeMorphism.lean` sends `i` to the standard complex
structure `J`, with `J² = -1`, symplectic invariance, and positivity.
`ActualHodgeTypeDatum.lean` packages the faithful identity representation and
the rational perfect alternating form.  `GL2DeligneAxioms.lean` proves SV1 by
the cubic commutator identity, SV2 by Cartan positivity on traceless real
matrices, and SV3 by an explicit proof that every rational Lie ideal of
`sl₂(ℚ)` is zero or all of `sl₂`, with a positive Killing direction in the
nonzero factor.  `ModularCurveShimuraDatum.lean` packages the resulting actual
modular-curve datum and proves that the trivial Deligne morphism cannot satisfy
it, providing the required separating negative example.

**Probe status.**  The self-contained combined R1A/R1B scratch probe passes,
as do the focused `GL₂` reductivity, Deligne-axiom, and `sl₂` simplicity
probes.  No production source check, module build, global gate, or audit is
claimed for this checkpoint.

**Exact current theorem/frontier.**  R1C is the highest-leverage unresolved
edge.  Construct the honest represented adjoint group `PGL₂/ℚ` as the
scheme-theoretic image of the actual adjoint representation
`GL₂ → GL(sl₂) ≅ GL₃`, together with the factored quotient morphism.  The
current scratch proof already constructs, over an arbitrary commutative ring,
the three-dimensional traceless-matrix basis, conjugation linear equivalence,
and multiplicative representation `GL₂ → GL₃`.  Naturality under ring maps is
the immediate unfinished lemma.

**Failed approaches worth remembering.**  `HopfIdeal.quotientAffineGroup`
represents closed subgroups because coordinate rings are contravariant; it is
not a quotient-group constructor and cannot by itself define `GL₂/Gₘ`.
Pinned Mathlib has no packaged bialgebra range or represented group-image
constructor.  The efficient route is therefore the kernel Hopf ideal of the
adjoint coordinate pullback over `ℚ`, using tensor-injectivity over a field,
then quotienting `O(GL₃)` by that kernel.  A broad nine-coordinate `simp` proof
of adjoint naturality exhausted heartbeats; use the abstract map on traceless
matrices, its three coordinate functions, and one-coordinate rewrites instead.
Do not substitute `GL₂` for its adjoint group, and do not detour through a
generic orthogonal-group construction unless the image proof genuinely fails.

**Exact next mathematical action.**  Finish in
`/private/tmp/GL2AdjointRepresentationProbe.lean` the lemma that conjugation on
traceless matrices commutes with a ring homomorphism, then derive naturality of
the `GL₂ → GL₃` representation.  Use that naturality and multiplicativity to
construct the bialgebra map `O(GL₃) → O(GL₂)`.  Next prove its kernel is a Hopf
ideal over `ℚ`, define the quotient affine group and the factored morphism, and
identify the scalar kernel.  Only after that complete probe passes should the
R1C theorem be merged into a focused production file.

General Target M remains open.  No indispensable user input is missing, and
neither `.codex-runs/TARGET_M_COMPLETE` nor `.codex-runs/NEEDS_USER` is
created.

---

## Invocation checkpoint — represented `PGL₂` and central adjoint quotient (2026-08-26, newest authoritative)

**Mathematical progress.**  The R1C represented-group construction has moved
from a partial scratch representation to a complete central quotient
presentation.  `RequestProject/Vasiu/GL2AdjointGroup.lean` constructs the
three-dimensional traceless-matrix module over every commutative ring, the
conjugation representation `GL₂ → GL₃`, and its naturality under arbitrary
ring maps.  Naturality supplies the actual bialgebra pullback
`O(GL₃) → O(GL₂)`.  Over a field, the kernel of an arbitrary bialgebra map is
proved to be a Hopf ideal by tensoring the injective quotient factor and using
flatness.  The quotient of `O(GL₃)` by this kernel therefore represents the
scheme-theoretic image `pgl2`, with a factored map `adjointQuotient : GL₂ →
pgl2` whose coordinate map is injective.

The pointwise kernel is now proved central over every rational algebra.  The
proof evaluates the represented morphism as the conjugation action on `sl₂`,
shows that a matrix acting trivially commutes with the two elementary
off-diagonal matrices, and concludes explicitly that it is scalar.  The
theorem `adjointCentralQuotientPresentation` packages the actual kernel
equality and schematic dominance; no quotient-group object is postulated.

**Verification status.**  `/private/tmp/GL2AdjointRepresentationProbe.lean`
passes with the entire production theorem body and the quotient-presentation
endpoint.  This is **PROBE PASSES** only.  No production source check, module
build, broad build, gate, or audit was run.

**Exact current theorem/frontier.**  The next unresolved R1C statement is
`GL2Adjoint.adjointQuotient.IsFppfSurjective`, equivalently faithful flatness
and finite presentation of the actual inclusion from the scheme-theoretic
image coordinate algebra into `O(GL₂)`.  Together with
`adjointCentralQuotientPresentation`, this will yield the actual
`IsCentralQuotient GL2Adjoint.centre GL2Adjoint.adjointQuotient` required to
identify the represented image as the adjoint quotient.  After that, R1C must
derive the adjoint Deligne datum and reflex field from the concrete modular
curve datum rather than accepting either as a boundary function.

**Failed approaches worth remembering.**  The quotient coordinate ring alone
does not make its injection faithfully flat; this is the substantive standard
theorem that `GL₂ → PGL₂` is a central `Gₘ`-torsor.  Do not infer fppf
surjectivity merely from coordinate injectivity.  The direct nine-coordinate
adjoint simplification remains too expensive; the passing proof uses abstract
conjugation naturality and one coordinate at a time.  Universe-polymorphic
point algebras require the ring-map naturality lemmas to use separate source
and target universes.

**Exact next mathematical action.**  State the narrow standard quotient
theorem at the actual constructed morphism (permitted B_SRC for R1C), or prove
its two coordinate-ring clauses directly if the pinned algebra API exposes
the required `Gₘ`-torsor/invariant-ring theorem.  Apply it to obtain
`adjointCentralQuotient`, then construct the modular-curve adjoint datum by
factoring the conjugation action through `pgl2` and compute its reflex field.

General Target M remains open.  No indispensable user input is missing, and
neither stop marker is created.

## Invocation checkpoint — actual adjoint datum and computed modular reflex field (2026-08-26, newest authoritative)

**Mathematical progress.**  R1C now has an actual concrete adjoint datum for
the modular curve.  `GL2AdjointGroup.lean` isolates the exact standard theorem
that the constructed map `GL₂ → pgl2` is fppf (the permitted narrow B_SRC
boundary), upgrades the proved central quotient presentation when that theorem
is supplied, constructs the real base change, and factors every real `GL₂`
Hodge morphism through it.  `ModularCurveAdjointDatum.lean` instantiates this
with the actual Deligne morphism `ModularCurveShimura.h`, so its adjoint group
and adjoint Hodge map are constructions rather than caller-selected fields.

`ModularCurveCocharacter.lean` constructs the Hodge cocharacter
`Gₘ → GL₂`, `z ↦ diag(z,1)`, as an actual bialgebra morphism and proves all
four coordinate values.  It then composes this map with the represented
adjoint quotient.  Over `ℂ`, an explicit matrix and inverse prove that the
complex-multiplication cocharacter matrix is conjugate to this rational
representative.  Finally, the absolute-Galois stabilizer is defined as the
actual `MulAction.stabilizer` of the Laurent-coordinate matrix over
`AlgebraicClosure ℚ`; every Galois element is proved to fix its entries, the
stabilizer is proved to be `⊤`, and `InfiniteGalois.fixedField_bot` computes
the resulting `ReflexNumberField` as `ReflexNumberField.rat`.  The adjoint
datum exposes this computed field directly.

**Verification status.**  The complete cocharacter/reflex-field scratch file
passes, as does the downstream actual-adjoint-datum probe.  Focused `.olean`
refreshes pass for `GL2AdjointGroup`, `GL2SplitReductive`,
`ModularCurveHodgeMorphism`, and `ModularCurveCocharacter`.  No production
source check of `ModularCurveAdjointDatum`, downstream regression, broad
build, gate, or audit ran.

**Exact current theorem/frontier.**  The next unresolved honesty statement is
the Hopf-level comparison between the actual Deligne morphism and the matrix
used in `complexifiedHodgeMatrix_isConjugate`: construct the complex splitting
`Gₘ,ℂ → (DeligneTorus)_ℂ`, base-change `ModularCurveShimura.h` to `ℂ`, and
prove that the resulting represented matrix is
`ModularCurveCocharacter.complexifiedHodgeMatrix`.  That theorem will connect
the computed Galois stabilizer to the actual `h` without relying on the
expected matrix formula.  The other explicit R1C boundary remains the narrow
`StandardAdjointQuotientFppfTheorem`, i.e. the classical theorem that
`GL₂ → GL₂/Gₘ` is faithfully flat and finitely presented.

**Failed approaches worth remembering.**  Coordinate injectivity does not
imply faithful flatness, and the pinned library has no strong-grading or
invariant-ring theorem that directly proves fppf surjectivity of this
inclusion.  The reflex field must not be declared `ℚ` by abbreviation alone;
the passing construction uses an actual Galois stabilizer and fixed field.
The matrix conjugacy theorem by itself is not yet the Hopf-level extraction of
the cocharacter from `h`; preserve that distinction until the complex
splitting comparison is proved.

**Exact next mathematical action.**  In a small probe, construct the two
coordinate maps for the complex splitting of the Deligne torus, precompose
the complex base change of `ModularCurveShimura.h` with the first-factor
inclusion, and prove its four `GL₂` coordinate values.  Identify those values
with `complexifiedHodgeMatrix`, then make the stabilizer/reflex-field theorem
explicitly consume that comparison.

General Target M and its required dependency chain remain open.  No
indispensable user input is missing, and neither completion marker is created.

---

## Invocation checkpoint — actual Hodge cocharacter extracted from `h` (2026-08-26, newest authoritative)

**Mathematical progress.**  The R1C honesty gap between the actual Deligne
morphism and the reflex-field cocharacter calculation is closed.
`RequestProject/Vasiu/ModularCurveHodgeCocharacter.lean` constructs the first
factor in the standard complex splitting
`Gₘ,ℂ → (DeligneTorus.affineGroup)_ℂ` as an actual represented group
morphism.  Its Hopf pullback is obtained from the invertible Laurent matrix
`[(T+1)/2, i(T-1)/2; -i(T-1)/2, (T+1)/2]`.

The determinant is proved to be `T`; the defining Deligne-torus equations
are proved and the map descends through the actual quotient; counit and
comultiplication are then proved on quotient generators.  Base-changing
`ModularCurveShimura.h` to `ℂ` and composing with this first factor gives
`fromActualHodge`, whose four rational `GL₂` coordinates are the entries of
that Laurent matrix.  Every specialization `T ↦ z` is proved equal to
`ModularCurveCocharacter.complexifiedHodgeMatrix z`, and hence conjugate to
the rational representative `diag(z,1)` used by the Galois-stabilizer and
reflex-field computation.  `ModularCurveAdjointDatum.lean` now imports this
comparison before exposing `adjointReflexField = ℚ`.

**Verification status.**  **PROBE PASSES:**
`/private/tmp/DeligneComplexSplittingProbe.lean`.  **PRODUCTION SOURCE CHECK
PASSES:** the new focused module passed before its final specialization
consequence was added.  **MODULE BUILD / .olean REFRESH PASSES:**
`lake build RequestProject.Vasiu.ModularCurveHodgeCocharacter` after the final
theorem.  **DOWNSTREAM REGRESSION PASSES:** focused `lake env lean` on
`RequestProject/Vasiu/ModularCurveAdjointDatum.lean`.  No broad build, global
gate, or audit ran.

**Exact current theorem/frontier.**  R1C now derives the modular Hodge
cocharacter matrix and rational conjugacy class from the actual `h`; the only
retained R1C source boundary is the explicitly narrow classical fppf theorem
for `GL₂ → GL₂/Gₘ`.  The shortest unresolved path is R1D.  The current
`ModelGeometryBoundary.genericShimuraVariety` still asks the caller for the
generic Shimura scheme.  For the actual modular datum and computed reflex
field `ℚ`, the missing mathematical statement is existence (with its
canonical characterization) of the finite-level modular-curve Shimura model
over `ℚ` for an actual level subgroup.

**Failed approaches worth remembering.**  Division by numeral literals does
not elaborate directly in the Laurent algebra; coefficients must enter via
`LaurentPolynomial.C`.  Broad `simp`/`ring_nf` on the four tensor-coalgebra
identities is slow and unstable.  The passing proof first moves Laurent
coefficients through tensor products, proves the scalar identities
separately, and finishes the resulting module equalities with `module`.
Coordinate injectivity still must not be used to infer fppf surjectivity.

**Exact next mathematical action.**  In a small focused probe, define
`IsCanonicalShimuraModel` for the actual modular datum, actual finite level,
and `ModularCurveShimura.adjointReflexField`; state the precise classical
existence/uniqueness theorem as the R1D narrow B_SRC boundary allowed by the
roadmap, and use `Classical.choose` to construct the canonical generic
Shimura variety.  Then fill the corresponding
`ModelGeometryBoundary.genericShimuraVariety` value from that construction
rather than caller input, before attacking finite-map functoriality.

General Target M remains open.  No indispensable user input is missing, and
neither completion marker is created.

---

## Invocation checkpoint — represented modular adjoint reductivity (2026-08-26, newest authoritative)

**Mandatory frontier comparison.**  R1B literal-boundary bridging would have
to replace the coordinated `Datum`, `MapsDatum`, adjoint, and reflex operations
before it could retire a public dependency.  R1D can retire the caller-chosen
generic Shimura variety, but first needs an honest canonical characterization
and a level-indexed existence/uniqueness theorem.  The R1E/M1 field inventory
is not plumbing: besides the constructed group and datum objects it still
contains missing abelian-type isogeny, good-embedding, integral-model,
normalization, pro-etale, and ICM suppliers.  R1C adjoint reductivity therefore
had the best immediate named-consumer/effort ratio for this cycle.

**Mathematical progress.**  `ModularCurveAdjointReductivity.lean` isolates SGA
3, Expose XXII, Corollaire 4.3.2 at the actual represented quotient
`GL2Adjoint.adjointQuotient : GL2 -> pgl2`.  The theorem
`GL2Adjoint.pgl2_isReductive` combines that narrow source input with the proved
nonempty-root reductivity of `GL2` and the constructed central quotient.
`ModularCurveAdjointDatum.lean` immediately consumes it in
`ModularCurveShimura.adjointGroup_isReductive`, whose conclusion has exactly
the type required by
`CorrectedGoodHodgeCoverSourceData.adjointReductive` for the modular candidate.

**A/B/C classification.**  Rule B, `B_SRC`: SGA 3 supplies reductivity of the
representable quotient by an invariant multiplicative-type subgroup.  The
boundary is actual-object indexed and semantically prior; it contains no
Shimura, model, or transfer conclusion.  The already separate classical fppf
theorem for `GL2 -> GL2/Gm` remains unchanged.

**Verification status.**  Focused `lake env lean` checks pass for
`RequestProject/Vasiu/ModularCurveAdjointReductivity.lean` and its direct
consumer `RequestProject/Vasiu/ModularCurveAdjointDatum.lean`.  No focused
module build, broad build, global gate, or retired audit subsystem ran.

**Honest dependency status.**  The modular supplier is now constructed from
the exact classical quotient input, but the generic
`CorrectedGoodHodgeCoverSourceData.adjointReductive` field remains in the
public carrier.  Thus this cycle advances `caller_adjoint_reductive` but does
not claim it retired.  General Target M remains open and no M1 completion
marker is created.

**Required rescan after the theorem.**  The next cycle must compare the R1B
literal semantic bridge against R1D canonical-model construction and the
remaining R1E/M1 missing-field cone; it must not extend the adjoint neighborhood
merely because the focused files are now warm.

---

## Invocation checkpoint — caller adjoint reductivity retired (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B can retire several semantic choices,
but only through a coordinated literal replacement of `Datum`,
`IsShimuraPair`, `MapsDatum`, `adjointDatum`, and `reflexField`. R1C already had
the represented quotient and a concrete reductivity supplier. R1D initially
looked shortest, but source inspection showed that the current three-field
`GenericShimuraVariety` has no moduli, complex-uniformization, or reciprocity
data with which to define canonicity; asserting mere existence would admit an
arbitrary or empty scheme and would be a conclusion-shaped oracle. The R1E/M1
cone remains broad, as inventoried below. The selected edge was therefore the
redundant R1C carrier field.

**Theorem actually proved.** The field
`CorrectedGoodHodgeCoverSourceData.adjointReductive` is removed. The carried
actual integral model now retains only
`adjointIntegralModel_genericFibreReductive`, the SGA 3 base-change theorem at
its actual rational generic fibre. The theorem `adjointReductive` derives
reductivity of the actual adjoint group through the already carried
`genericFibreComparison_isIso`. Thus `CorrectedPreabelianTransferData` and its
good-Hodge-cover member no longer ask the caller to select reductivity of the
downstream adjoint group.

**A/B/C classification.** Rule **B**, exact citation SGA 3, Exposé XIX,
Definition 2.7: reductivity is stable under base change. The retained input is
actual-model-indexed and semantically prior. The isomorphism transport is Lean
mathematics already proved in `ReductiveGroupScheme.lean`.

**Complete R1E/M1 field inventory.** Status means current availability for the
nontrivial modular candidate, not mere type-correct inhabitability.

`CorrectedGoodHodgeCoverSourceData`:

- **CONSTRUCTED:** `five_le_p`, `adjointGroup`, `totallyRealField`,
  `coverGroup`, `coverToAdjoint`, `coverCentre`, and
  `coverCentre_isCentral`.
- **NARROW_B_SRC:** `coverToAdjoint_isCentralQuotient` (only its standard fppf
  quotient half), `derivedIsogeny` (Va3 6.5.1.1(b), after actual derived
  groups exist), and `adjointIntegralModel_genericFibreReductive` (SGA 3 XIX
  2.7, after the actual integral model exists).
- **MISSING:** `adjointDatum`, `adjointIsShimuraPair`,
  `adjointIsAdjointAbelianType`, `simpleAdjointGroupOverF`,
  `isWeilRestriction`, `coverDatum`, `coverIsShimuraPair`,
  `coverIsHodgeType`, `coverToAdjoint_mapsDatum`,
  `coverAdjointDatum_eq`, `coverDerived`, `reflexFieldCompatibility`,
  `goodLatticeContext`, `goodLatticeAtP`, `goodEmbeddingAtP`,
  `coverIntegralModel`, `adjointIntegralModel`, and `levelCompatibility`.

`CorrectedPreabelianTransferData`:

- **CONSTRUCTED:** none as a complete field for a fixed honest nondegenerate
  target; the general K consumer is constructed, but it does not choose the
  actual M1 target or its semantic objects.
- **NARROW_B_SRC once the actual semantic indices exist:** `baseModel_isICM`
  (classical PEL/modular integral-model existence), `baseTower` (the actual
  finite-level Shimura tower), and the package consisting of `coverModel`,
  `coverGenericToBaseModel`, `coverNormalization`,
  `coverNormalization_over`, `coverNormalization_isNormalization`,
  `coverModel_proEtale`, and `coverModel_isICM` (GST Corollary 8.2.3 on the
  actual base/cover objects). Their scheme carriers may be selected only as
  witnesses of those exact source theorems, not as arbitrary caller objects.
- **MISSING:** `hodgeCover`, `targetGroup`, `targetDatum`,
  `targetIsShimuraPair`, `targetToBase`, `targetToBase_mapsDatum`,
  `targetDerived`, `baseDerived`, `derivedIsogeny`,
  `derivedIsogeny_commutes`, `derivedIsogeny_isCentralIsogeny`,
  `targetIntegralModel`, `levelCompatibility`,
  `coverDerivedIdentification`, `coverDerivedIdentification_isIso`,
  `targetToCover`, `targetToCover_mapsDatum`,
  `targetToCover_derived_commutes`,
  `targetToCover_derived_isCentralIsogeny`,
  `targetToCover_levelCompatibility`, `coverReflexField_eq`,
  `baseReflexField_le`, `basePrime`, `targetPrime`,
  `targetPrime_liesOver`, and `baseModel`. The seven cover-model fields listed
  above also remain operationally missing until their narrow source package
  is instantiated. Most importantly, no nondegenerate target distinct from
  the already-known cover has yet been selected and constructed.

**Boundary metrics.** `B_SEM 13 → 13`; authoritative `B_SRC` replaces one
downstream caller theorem by one narrower source theorem; transfer-cone
`B_ORACLE` remains zero despite the lexical census retaining one historical
declaration; `B_TOY 0 → 0`.

**Checks passed.** `/private/tmp/AdjointReductiveEliminationProbe.lean` and
direct `lake env lean` on
`RequestProject/Conditional/CorrectedHodgeCoverSourceData.lean`; the focused
source reports only `propext`, `Classical.choice`, and `Quot.sound` for its
printed consequences. `git diff --check` passes. No broad build, audit-root
build, global report, or retired semantic harness ran.

**First remaining dependency.** R1B literal semantics now has the best next
retirement opportunity: connect the constructed modular and adjoint Hodge
morphisms, literal SV predicates, constructed quotient map, and computed
reflex field to a non-caller-selected public semantic carrier. Do not return to
R1D until the canonical-model predicate has honest moduli or reciprocity data.

---

## Invocation checkpoint — caller adjoint datum retired (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's literal-semantic bridge can retire
several fields, but it requires a coordinated replacement of the current
Shimura vocabulary. R1D remains blocked on an honest canonical-model
characterization rather than mere scheme existence. R1E/M1 still has the
broad missing-field cone inventoried above. R1C contained a smaller direct
production edge: `CorrectedGoodHodgeCoverSourceData` asked the caller to choose
an `adjointDatum` separately from `coverDatum` and then prove that it equalled
`S.adjointDatum coverDatum`.

**Dependency retired.** The caller-selected `adjointDatum` field and the
compensating `coverAdjointDatum_eq` field have been removed. The public
`C.adjointDatum` API is now an abbreviation for
`S.adjointDatum C.coverDatum`, and `C.coverAdjointDatum_eq` is the definitional
theorem `rfl`. Every datum-indexed production field now directly uses that
constructed value, including the pair predicates, datum map, derived-isogeny
family, and reflex-field compatibility.

**Classification.** This is an internal construction from the already fixed
semantic operation `ShimuraDatumBoundary.adjointDatum`, not a new source
boundary. It retires the additional caller choice without claiming that the
ambient adjoint-datum operation itself has yet been replaced by literal
Shimura semantics.

**Checks passed.** Direct `lake env lean` on
`RequestProject/Conditional/CorrectedHodgeCoverSourceData.lean` succeeds and
reports only `propext`, `Classical.choice`, and `Quot.sound` for the printed
consequences. `git diff --check` passes. No broad build, audit-root build,
global report, or retired semantic harness ran.

**Boundary metrics.** The lexical census remains `B_SEM 13`, `B_ORACLE 1`,
and `B_TOY 0` because it counts the ambient semantic vocabulary rather than
fields of the good-Hodge-cover carrier. The named public dependency
`caller_adjoint_datum` is nevertheless eliminated from that carrier.

**Next focused action.** A fresh named `.olean` is required before checking
downstream importing consumers, so this cycle leaves exactly one focused build
request for `RequestProject.Conditional.CorrectedHodgeCoverSourceData` and
stops as required.

---

## Invocation checkpoint — literal modular semantics build prerequisite (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1C's remaining fppf quotient theorem is
already an exact actual-object B_SRC input and does not itself retire another
caller semantic choice. R1D still lacks enough moduli or reciprocity structure
to state a non-vacuous canonical-model characterization. The R1E/M1 inventory
has a substantially broader missing-field cone. The selected edge is therefore
the R1B literal bridge from the constructed modular `h`, SV1/SV2/SV3 proofs,
represented adjoint quotient, and computed reflex field to the public
`ShimuraDatumBoundary` consumed by `TargetMResidualBoundary`.

**Attempt and exact blocker.** A focused probe was prepared at
`/private/tmp/ModularLiteralSemanticsProbe.lean`. Its first import check stopped
before elaboration because
`RequestProject.Vasiu.ModularCurveAdjointDatum.olean` does not yet exist. That
module is genuinely required: the proposed literal boundary uses the actual
`PGL2` group, quotient map, adjoint Hodge morphism, and computed reflex field.
Per the focused-build rule, no substitute import, production edit, broad build,
or audit was attempted.

**Next focused action.** Build exactly
`RequestProject.Vasiu.ModularCurveAdjointDatum`, then run the existing probe.
If it passes, merge the literal modular semantic predicates and connect the
fixed boundary to a modular specialization of the public Target-M spine.
No public dependency was retired in this cycle.

---

## Invocation checkpoint — literal modular boundary reaches the Target-M residual carrier (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1C's remaining fppf quotient theorem is
already an acceptable actual-object B_SRC and retires no further caller
choice. R1D remains blocked on a non-vacuous canonical-model characterization.
R1E/M1 retains the broad missing-field cone recorded in the preceding
inventory. R1B was selected because the focused adjoint build was now fresh
and its constructed semantics could immediately fill
`TargetMResidualBoundary.shimuraDatum`.

**Dependency retired.**
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` constructs the modular
`ShimuraDatumBoundary` internally. Its two data are the actual `GL₂` cover
and represented `PGL₂` adjoint datum; its pair predicates use the literal
SV1/SV2/SV3 conditions, nonzero symplectic polarization, actual quotient and
Hodge-factorization; and its maps, adjoint operation, and computed reflex field
are definitions. `targetMResidualBoundary` directly supplies this fixed value
to the public Target-M residual carrier, so the modular specialization no
longer asks its caller to select `shimuraDatum`.

**Separating witness.** `trivialH_fails_literal_axioms` proves that the trivial
Deligne morphism fails literal SV2.

**A/B/C classification.** The bridge is internal Lean mathematics. No new
source theorem was introduced. The adjoint truth theorem consumes only the
already recorded actual-object-indexed SGA 3 fppf quotient and quotient
reductivity inputs.

**Boundary metrics.** The ambient generic lexical census is unchanged, but the
named modular-path dependency `caller_shimura_boundary` is eliminated from
`targetMResidualBoundary`; no B_ORACLE or B_TOY dependency is added. R1D and
the remaining R1E/M1 fields stay open, so M1 is not claimed.

**Checks passed.** Focused direct `lake env lean` on
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`; `git diff --check`;
the new module contains no `sorry`, `admit`, or custom axiom. No focused
module build, broad build, audit-root build, global report, or retired semantic
harness ran.

**Attempts.** The first scratch representation exposed an implicit-function
constructor mismatch. A richer dependent representation exposed that the
literal conditions had been hard-coded on `J` rather than stated on the
matrix extracted from the actual morphism. The third, narrowed representation
states SV1/SV2 on that actual matrix and passes.

**Next rescan.** Do not extend the semantic neighborhood automatically. The
next cycle must compare whether a field in the R1E inventory can now consume
this fixed boundary against the prerequisite needed to make R1D canonicity
non-vacuous.

---

## Invocation checkpoint — caller cover reflex-field equality retired (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B already retired the caller-selected
modular Shimura boundary, while its next good-cover construction has a broad
missing-field cone. R1C's remaining fppf quotient theorem is already an
acceptable actual-object B_SRC input. R1D remains blocked on a non-vacuous
canonical-model characterization. R1E therefore had the shortest direct
retirement edge: the caller-selected cover/base reflex-field equality used by
the prime transport and Va3 transfer adapter.

**Dependency retired.** `CorrectedPreabelianTransferData` no longer carries
`coverReflexField_eq` as a field. It now carries only
`toricReflexField_le_adjoint`, the actual intermediate-field inclusion
`E(toric) ⊆ E(adjoint)`. The theorem `coverReflexField_eq` derives the former
equality by rewriting the existing Vasiu 6.5.1.1(c) compositum identity and
using `sup_eq_left`. The cover-prime transport and
`gst_8_2_4_preabelian_transfer` immediately consume the derived theorem, so no
downstream transfer conclusion was weakened or assumed.

**A/B/C classification.** No new source theorem was added. The derivation is
internal Lean mathematics from the already carried source-shaped compositum
theorem plus a strictly weaker, semantically prior subfield inclusion. For the
literal modular candidate both toric and adjoint reflex fields are the already
computed field `ℚ`, so this replacement is constructible by reflexivity.

**Boundary metrics.** Generic lexical `B_SEM` is unchanged; authoritative
`B_SRC` is unchanged in count but one public input is strictly narrowed;
transfer-cone `B_ORACLE` remains zero; `B_TOY` remains zero. The named
dependency `caller_cover_reflex_field_equality` is retired. R1D and the other
R1E/M1 fields remain open, so M1 is not claimed.

**Checks passed.** `/private/tmp/ReflexEqualityProbe.lean`; direct focused
`lake env lean` on
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`;
`git diff --check`. The focused source reports only its pre-existing linter
warnings and the standard `propext`, `Classical.choice`, and `Quot.sound`
dependencies. No focused module build, broad build, audit-root build, global
report, or retired semantic harness ran.

**Attempts.** One proof representation was tried and passed: extensionality of
`ReflexNumberField`, the carried compositum equality, and `sup_eq_left`.

**Next rescan.** Compare an actual modular supplier for the new toric inclusion
and the remaining semantic fields against the first honest R1D canonicity
prerequisite. Do not extend the reflex-field neighborhood after its direct
consumer has been unblocked.

---

## Invocation checkpoint — modular good-cover constructor build prerequisite (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1C's remaining fppf quotient theorem is
already an admissible actual-object B_SRC input and does not retire a further
public choice. R1D remains blocked on a non-vacuous canonical-model
characterization. The full R1E/M1 inventory is much broader. The selected
edge is therefore the R1B-to-R1E constructor that fixes the actual modular
`GL₂` cover, represented `PGL₂` adjoint, cover and adjoint data, quotient
map, scalar centre, literal Shimura proofs, and computed reflex compatibility
inside `CorrectedGoodHodgeCoverSourceData`.

**Attempt and exact build boundary.** The focused constructor probe is at
`/private/tmp/ModularGoodCoverProbe.lean`. It leaves only the genuinely later
Weil-restriction, derived-isogeny, good-lattice, integral-model, and level
inputs as arguments. Its import check stopped before elaboration because
`RequestProject.Vasiu.ModularCurveLiteralSemantics.olean` does not yet exist.
That module is genuinely required by the direct production consumer. Per the
focused-build rule, no production proof edit, substitute import, broad build,
or retired audit command was attempted.

**Next focused action.** Build exactly
`RequestProject.Vasiu.ModularCurveLiteralSemantics`, then run the existing
probe and, if it passes, merge the constructor into the literal modular
semantics module. No named dependency was retired in this cycle, and no M1
completion marker is created.

---

## Invocation checkpoint — modular good-cover semantics constructed (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular boundary is already
constructed; replacing the remaining generic semantic vocabulary would require
a larger coordinated migration. R1C's fppf quotient theorem is an accepted
actual-object B_SRC and retires no additional caller choice. R1D still lacks a
non-vacuous moduli/reciprocity characterization of canonicity. The selected
R1E edge had the direct consumer `CorrectedGoodHodgeCoverSourceData` and the
smallest retirement cone.

**Dependency retired.** `ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData`
constructs the good-Hodge-cover carrier with the actual modular `GL₂` cover,
represented `PGL₂` adjoint, cover and adjoint data, literal Shimura and Hodge
type proofs, actual quotient map, scalar centre, central quotient proof, and
computed reflex-field compatibility fixed internally. The modular caller no
longer chooses any of those semantic objects or propositions.

**Remaining inputs.** The constructor asks only for the later
Weil-restriction realization, derived subgroup/isogeny family, good-lattice
and embedding witnesses, actual cover and adjoint integral models with the
narrow generic-fibre reductivity input, and level compatibility. It does not
construct R1D canonical models or a nondegenerate target distinct from the
cover, so M1 remains open.

**A/B/C classification.** Internal construction from the already proved
literal modular semantics and existing actual-object SGA 3 quotient inputs;
no new source boundary was introduced.

**Checks passed.** `lake env lean /private/tmp/ModularGoodCoverProbe.lean` and
direct `lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`.
No broad build, audit-root build, global report, R6/R7 regression, or retired
semantic harness ran.

**Attempts.** One proof representation was tried after the required focused
`.olean` became available, and it passed. The next cycle must rescan R1B,
R1C, R1D, and the remaining R1E/M1 fields rather than extending this
constructor's neighborhood.

---

## Invocation checkpoint — modular identity Weil restriction build prerequisite (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular bridge and its direct
good-cover semantic constructor are already present; another generic semantic
migration has a larger dependency cone. R1C's remaining fppf quotient theorem
is an admissible actual-object B_SRC input and retires no further caller
choice. R1D still lacks a non-vacuous moduli or reciprocity characterization
of canonicity. The smallest R1E edge is therefore the modular
Weil-restriction realization directly consumed by
`CorrectedGoodHodgeCoverSourceData`.

**Mathematical progress.** `IsWeilRestrictionOf.identity` constructs the
actual defining point adjunction for restriction of scalars along
`ℚ/ℚ`, using the tensor-product left unitor
`ℚ ⊗[ℚ] B ≃ₐ[ℚ] B`. The modular good-cover constructor now fixes its
totally real field to `ℚ`, its simple adjoint group over that field to the
represented `PGL₂`, and its Weil-restriction witness to this construction.
The former three caller parameters have been removed from the source text.

**A/B/C classification.** Internal construction from the identity-extension
tensor adjunction; no B_SRC input and no conclusion-shaped boundary is added.

**Verification and exact build boundary.**
`/private/tmp/IdentityWeilRestrictionProbe.lean` passes. Direct
`lake env lean` on
`RequestProject/Conditional/CorrectedHodgeCoverSourceData.lean` passes and its
printed endpoints report only `propext`, `Classical.choice`, and `Quot.sound`.
The importing modular consumer requires a fresh focused `.olean` for that
changed source module. Per policy, this cycle leaves exactly one focused build
request and stops before checking the consumer. The named dependency is
therefore advanced but is not recorded as retired until that focused consumer
check passes. No broad build, audit-root build, global report, R6/R7
regression, or retired semantic harness ran.

---

## Invocation checkpoint — modular identity Weil restriction consumed (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's next generic semantic migration has
a broader coordinated dependency cone. R1C's remaining fppf quotient theorem
is already an admissible actual-object B_SRC input. R1D still lacks a
non-vacuous moduli or reciprocity characterization of canonicity. R1E's
modular identity Weil-restriction edge therefore retained the best direct
retirement ratio after its focused dependency build succeeded.

**Dependency retired.** The direct production consumer
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` elaborates
with `TotallyRealUnramifiedField.rat hp`, represented `PGL₂`, and
`IsWeilRestrictionOf.identity` fixed internally. The modular caller no longer
chooses the totally real field, the simple adjoint group over that field, or
the Weil-restriction realization. The named dependency
`caller_modular_weil_restriction_semantics` is eliminated from this actual
modular good-cover path.

**A/B/C classification.** Internal construction from the identity-extension
tensor adjunction; no B_SRC theorem, semantic oracle, canonical-model claim,
or transfer conclusion was added.

**Check passed.** Direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` against
the refreshed `CorrectedHodgeCoverSourceData.olean`. No broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Attempts.** One consumer check was required and passed. Per the
anti-stagnation rule, the next cycle must rescan R1B, R1C, R1D, and the
remaining R1E/M1 inventory rather than extending this neighborhood. M1 remains
open.

---

## Invocation checkpoint — modular derived subgroup constructed (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is coordinated and broad. R1C's remaining fppf quotient theorem is already an
admissible actual-object B_SRC input. R1D still lacks a non-vacuous moduli or
reciprocity characterization of canonicity. R1E therefore had the shortest
direct retirement edge: the modular good-cover constructor still asked its
caller to choose the derived closed subgroup of the fixed cover `GL₂`.

**Mathematical progress.** `ModularCurveDerivedGroup.lean` constructs the
actual determinant morphism `GL₂ → 𝔾ₘ`. Its Laurent-coordinate pullback sends
`T` to the universal determinant; counit and comultiplication compatibility
are proved from the represented matrix Hopf formulas. The scheme-theoretic
kernel `ModularCurveDerived.specialLinear` is consequently an actual
represented closed subgroup, with its algebra-valued points characterized by
the kernel of the determinant character.

**Direct consumer advanced.** The source text of
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` no longer has
a `coverDerived` parameter. Its derived-isogeny input is indexed by the fixed
`specialLinear` subgroup, and its `coverDerived` field is filled internally by
that construction. The named dependency is not yet recorded as retired because
the importing consumer requires a fresh `.olean` for the new focused module.

**A/B/C classification.** Internal Lean mathematics; no B_SRC theorem,
semantic oracle, canonical-model claim, or transfer conclusion was added.

**Check passed.** `/private/tmp/ModularSL2Probe.lean` and direct focused
`lake env lean RequestProject/Vasiu/ModularCurveDerivedGroup.lean`. No broad
build, audit-root build, global report, R6/R7 regression, or retired semantic
harness ran.

**Attempts and exact build boundary.** A broad simplifier representation for
the determinant comultiplication was abandoned; the second representation
uses explicit group-like units and passes. The direct consumer now genuinely
requires `RequestProject.Vasiu.ModularCurveDerivedGroup.olean`, so exactly one
focused build request is left and this cycle stops. M1 remains open.

---

## Invocation checkpoint — modular derived subgroup consumed (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is coordinated and broad. R1C's remaining fppf quotient theorem is already an
admissible actual-object B_SRC input and retires no further caller choice. R1D
still lacks a non-vacuous moduli or reciprocity characterization of canonicity.
After the requested focused build succeeded, R1E's modular derived-subgroup
edge had the smallest direct retirement cone.

**Dependency retired.** The direct production consumer
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` now elaborates
with `ModularCurveDerived.specialLinear` fixed internally. The modular caller
no longer chooses the derived closed subgroup of its actual `GL₂` cover; the
remaining Va3 6.5.1.1(b) isogeny family is indexed by that constructed `SL₂`.
The named dependency `caller_modular_cover_derived` is eliminated from the
actual modular good-cover path.

**A/B/C classification.** Internal Lean mathematics from the represented
determinant character and its scheme-theoretic kernel; no B_SRC theorem,
semantic oracle, canonical-model claim, or transfer conclusion was added.

**Check passed.** Direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` against
the refreshed `ModularCurveDerivedGroup.olean`. No broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One direct consumer check was required and passed. R1D and the
remaining R1E/M1 fields stay open, so M1 is not claimed and no completion
marker is created.

---

## Invocation checkpoint — modular good-lattice construction build prerequisite (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular bridge already feeds
the public residual carrier, while its remaining generic semantic migration is
broad. R1C's remaining fppf quotient theorem is an admissible actual-object
B_SRC input and retires no additional caller choice. R1D still lacks the
moduli or reciprocity structure needed for a non-vacuous canonical-model
predicate. R1E therefore had the smallest direct retirement edge: the modular
good-cover supplier still asked its caller to choose the rank-two symplectic
space, faithful `GL₂ → GSp₂` representation, and `ℤ_(p)`-lattice.

**Mathematical progress.** `ModularCurveGoodLattice.lean` constructs the actual
identification of represented `GL₂(ℚ)` with linear automorphisms of `ℚ²` and
proves the determinant identity
`ψ(gx,gy) = det(g) ψ(x,y)`. This gives a faithful morphism into the actual
similitude group of the standard nonzero perfect alternating plane. The
standard span of the two coordinate vectors is constructed as a finitely
generated `ℤ_(p)`-submodule and proved to span `ℚ²`, producing an actual
`GoodLatticeSourceContext`.

**Direct consumer advanced.** The source text of
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` no longer has
a `goodLatticeContext` parameter. Its remaining good-lattice and good-embedding
inputs are indexed by `ModularCurveGoodLattice.context p hp`, and the carrier
field is filled by that construction. The named dependency is not yet recorded
as retired because the importing consumer requires a fresh focused `.olean`
for the new module.

**A/B/C classification.** Internal rank-two linear algebra and lattice
construction; no B_SRC theorem, semantic oracle, canonical-model claim, or
transfer conclusion was added.

**Checks and exact build boundary.** The scratch proof and direct
`lake env lean RequestProject/Vasiu/ModularCurveGoodLattice.lean` check pass;
`git diff --check` passes and the changed files contain no new `sorry`, `admit`,
or custom axiom. Exactly one focused build request is left for
`RequestProject.Vasiu.ModularCurveGoodLattice`; no broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** The determinant/similitude proof passed in the first
representation. The first lattice representation exposed only a definitional
carrier mismatch; the second unfolded the fixed plane explicitly and passed.
M1 remains open and no completion marker is created.

## Invocation checkpoint — modular good-lattice construction consumed (2026-08-26, newest authoritative)

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is coordinated and broad. R1C's remaining fppf quotient theorem is already an
admissible actual-object B_SRC input and retires no further caller choice. R1D
still lacks a non-vacuous moduli or reciprocity characterization of canonicity.
After the requested focused build succeeded, R1E's modular good-lattice edge
had the smallest direct retirement cone.

**Dependency retired.** The direct production consumer
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` elaborates
with `ModularCurveGoodLattice.context p hp` fixed internally. The modular
caller no longer chooses the nonzero rank-two symplectic space, faithful
`GL₂ → GSp₂` representation, or `ℤ_(p)`-lattice. The remaining
`goodLatticeAtP` and `goodEmbeddingAtP` inputs are propositions indexed by
that constructed context. Thus `caller_modular_good_lattice_context` is
eliminated from the actual modular good-cover path.

**Full R1E/M1 inventory classification.** In the modular good-cover carrier,
the prime-bound rank-two context and all earlier group/datum/quotient fields
are CONSTRUCTED; the two actual-object SGA 3 quotient inputs and generic-fibre
reductivity are NARROW_B_SRC; derived-isogeny, the two goodness propositions,
integral models, and level compatibility are MISSING. In the downstream
`CorrectedPreabelianTransferData`, target group/datum/maps and their derived
compatibilities require an honest nondegenerate target construction; target
integral data, finite comparison, levels, and primes remain MISSING; the
base/cover canonical models, tower, normalization, pro-etaleness, and ICM
claims remain the R1D MISSING/NARROW_B_SRC cone. No field is counted as solved
by merely storing a requested downstream theorem.

**A/B/C classification.** Internal rank-two linear algebra and lattice
construction; no B_SRC theorem, semantic oracle, canonical-model claim, or
transfer conclusion was added.

**Check passed.** Direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` against
the refreshed `ModularCurveGoodLattice.olean`. No broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One direct consumer check was required and passed. R1D and the
remaining R1E/M1 fields stay open, so M1 is not claimed and no completion
marker is created. The next cycle must rescan R1B, R1C, R1D, and the remaining
R1E/M1 fields rather than extending the lattice neighborhood.

---

## Invocation checkpoint — modular good-lattice predicate build prerequisite (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is coordinated and broad. R1C's remaining fppf quotient theorem is already an
admissible actual-object B_SRC input. R1D still lacks a non-vacuous moduli or
reciprocity characterization of canonicity. R1E had the shortest direct
weakening edge: the modular good-cover constructor still asked its caller for
the entire good-lattice conjunction even though perfectness of the constructed
standard lattice is concrete rank-two arithmetic.

**Mathematical progress.** `ModularCurveGoodLattice.lean` now gives the standard
`ℤ_(p)`-lattice an explicit integral basis. Pulling back the standard perfect
alternating form along its coordinate equivalence constructs the integral
form, proves it perfect alternating, and proves that its rational values equal
the original symplectic form. Thus
`ModularCurveGoodLattice.lattice_inducesPerfectForm` proves condition (1) of
Vasiu §5.8.3 internally.

**Direct consumer advanced.** The source text of
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` no longer asks
for the whole `IsGoodLatticeWithRespectTo` conjunction. It asks only for the
remaining actual-context assertion that the integral Zariski closure is
reductive and combines it with the constructed perfectness theorem. The named
dependency is not yet recorded as retired because this importing consumer
requires a fresh focused `.olean` for `ModularCurveGoodLattice`.

**A/B/C classification.** Internal rank-two integral linear algebra; no B_SRC
theorem, semantic oracle, canonical-model claim, or transfer conclusion was
added.

**Checks and exact build boundary.** The scratch proof and direct focused
`lake env lean RequestProject/Vasiu/ModularCurveGoodLattice.lean` check pass.
Exactly one focused build request is left for
`RequestProject.Vasiu.ModularCurveGoodLattice`; no broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One mathematical representation was used: the explicit standard
basis and coordinate pullback of the standard alternating form. Lean coercion
alignment was resolved within that representation. M1 remains open and no
completion marker is created.

---

## Invocation checkpoint — modular good-lattice predicate consumed (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is coordinated and broad. R1C's remaining fppf quotient theorem is already an
admissible actual-object B_SRC input and retires no further caller choice. R1D
still lacks a non-vacuous moduli or reciprocity characterization of canonicity.
After the focused good-lattice build succeeded, R1E's pending direct-consumer
check had the best named-dependency retirement to effort ratio.

**Dependency retired.** The direct production consumer
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` now elaborates
with `ModularCurveGoodLattice.lattice_inducesPerfectForm p hp` fixed
internally. The modular caller no longer supplies the full
`IsGoodLatticeWithRespectTo` conjunction. It supplies only the remaining
actual-context proposition that the integral Zariski closure is reductive.
Thus `caller_modular_good_lattice_proposition` is eliminated and replaced by
the strictly weaker `caller_modular_reductive_zariski_closure` dependency.

**A/B/C classification.** Internal rank-two integral linear algebra; no new
B_SRC theorem, semantic oracle, canonical-model claim, or transfer conclusion
was added.

**Check passed.** Direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` against
the refreshed `ModularCurveGoodLattice.olean`. No broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One direct consumer check was required and passed. R1D and the
remaining R1E/M1 fields stay open, so M1 is not claimed and no completion
marker is created. The next cycle must rescan R1B, R1C, R1D, and the remaining
R1E/M1 inventory rather than extending the lattice neighborhood.

---

## Invocation checkpoint — caller modular good-embedding proposition retired (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The remaining generic R1B migration is a
coordinated semantic replacement; R1C's fppf quotient theorem is already an
admissible actual-object B_SRC input; and R1D still lacks the moduli or
reciprocity data required for non-vacuous canonicity. In the R1E inventory,
Va3 Corollary 5.8.6 had an immediate direct consumer and the best
dependency-retirement-to-effort ratio.

**Dependency retired.** The modular
`correctedGoodHodgeCoverSourceData` constructor no longer accepts a caller
proof of `IsGoodEmbeddingWithRespectTo` at the constructed rank-two context.
`VasiuCorollary586` records the exact source implication from a good lattice
under `p ≥ max(5, dim_Q(W) / 2)`. Lean computes the modular space dimension as
two, discharges the bound from `five_le_p`, combines the constructed perfect
form with the remaining reductive-closure premise, and derives
`goodEmbeddingAtP` internally.

**A/B/C classification.** Rule **B**, exact citation Va3 Corollary 5.8.6,
source lines 4505--4511. The source input is uniform in the actual context and
contains no selected modular witness, integral/canonical model, or transfer
conclusion. The named dependency
`caller_modular_good_embedding_proposition` is retired; the remaining
`caller_modular_reductive_zariski_closure` dependency is unchanged.

**Boundary metrics.** Generic `B_SEM` is unchanged; `B_SRC` gains the exact
Corollary 5.8.6 implication; transfer-cone `B_ORACLE` remains zero; `B_TOY`
remains zero. R1D and the downstream integral-model/M1 fields remain open.

**Checks passed.** `/private/tmp/ModularGoodEmbeddingProbe.lean`; direct
focused `lake env lean` on
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`; `git diff --check`.
No focused module build, broad build, audit-root build, global report, R6/R7
regression, or retired semantic harness ran.

**Attempts.** The first probe was blocked before theorem elaboration by the
stale importing `ModularCurveLiteralSemantics.olean`; importing the already
fresh focused good-lattice module directly exposed the intended declarations.
The mathematical representation then passed, and the production source check
passed. M1 remains open and no completion marker is created.

---

## Invocation checkpoint — standard modular cover integral model constructed (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular bridge already feeds
the public residual carrier, while the remaining generic migration is broad.
R1C's quotient inputs are narrow actual-object source theorems. R1D still
requires a genuine moduli/reciprocity characterization. The first selected
R1E closure proposition could not be proved honestly because the existing
`GoodEmbeddingBoundary` stores an arbitrary predicate on a point-level context
with no represented integral closure. The cycle therefore switched to the
independent standard cover integral-model field.

**Dependency retired.** `correctedGoodHodgeCoverSourceData` no longer asks its
caller to choose an `IntegralModelAtP` for the modular `GL₂`. The actual model
is fixed to represented `GL₂/ℤ_(p)`; its generic-fibre comparison with
`GL₂/ℚ` is the inverse of the already proved general-linear bialgebra
base-change equivalence. Level compatibility is now indexed by this internally
constructed model.

**A/B/C classification.** Rule **B**. `SGA3StandardGL2Reductivity` retains only
the classical reductivity of the fixed split `GL₂/ℤ_(p)`, cited to SGA 3,
Exposé XXII §1.13 and Exposé XXIII §3.5. It contains no selected model,
generic-fibre comparison, Shimura variety, level, or transfer conclusion. The
named dependency `caller_modular_cover_integral_model` is retired.

**Boundary metrics.** Generic `B_SEM` is unchanged; `B_SRC` gains one narrow
actual-object theorem; transfer-cone `B_ORACLE` remains zero; `B_TOY` remains
zero. The modular reductive Zariski-closure predicate, adjoint integral model,
R1D canonical model, and downstream M1 fields remain open.

**Checks passed.** `/private/tmp/GeneralLinearBaseChangeProbe.lean`,
`/private/tmp/ModularIntegralModelProbe.lean`, direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, and
`git diff --check`. No focused build, broad build, audit-root build, global
report, R6/R7 regression, or retired semantic harness ran.

**Failed approach worth retaining.** An actual theorem about the standard
integral `GL₂` closure cannot prove
`E.IsReductiveZariskiClosureWithRespectTo ctx` for an arbitrary caller-chosen
`GoodEmbeddingBoundary E`; doing so would require a conclusion-shaped adapter.
The eventual closure repair must first replace that semantic predicate with an
actual represented closure construction.

**Attempts.** One scalar-extension construction was probed before discovering
and reusing the existing production bialgebra equivalence; the standard model
then passed in one representation. M1 remains open and no completion marker is
created.

---

## Invocation checkpoint — standard modular adjoint integral model selected internally (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds `TargetMResidualBoundary`, while its remaining generic migration
is broad. R1C's represented `PGL₂`, quotient, centre/kernel, adjoint datum, and
reflex field are constructed; its remaining classical quotient facts are
narrow actual-object source inputs. R1D still lacks the non-vacuous
moduli/reciprocity predicate required before canonical-model existence can be
used honestly. In R1E, the modular good-cover constructor still accepted an
entire caller-selected adjoint integral model and therefore had the best
named-dependency retirement to effort ratio.

**Dependency retired.** `correctedGoodHodgeCoverSourceData` no longer accepts
an `IntegralModelAtP` for the modular adjoint `PGL₂`, nor a separate
generic-fibre reductivity proof for that selected model.
`SGA3StandardPGL2IntegralModelExistence` is the narrow actual-object theorem
that the fixed represented `PGL₂/ℚ` has the standard reductive
`ℤ_(p)`-model. `standardAdjointIntegralModel` chooses that model internally,
and level compatibility is indexed by its resulting fixed hyperspecial level.
Thus `caller_modular_adjoint_integral_model` is eliminated from the actual
modular good-cover path.

**A/B/C classification.** Rule **B**, SGA 3 Exposé XXII, Corollaire 4.3.2:
central quotients by multiplicative-type subgroups are represented and
reductive, compatibly with base change. The retained theorem is indexed by the
actual represented modular adjoint group and contains no Shimura variety,
canonical model, level choice, or transfer conclusion.

**Boundary metrics.** Modular-path `B_SEM` is strictly reduced by removal of
the caller-selected adjoint integral model. The former raw model plus separate
generic-fibre theorem inputs are replaced by one narrow `B_SRC` existence
theorem. Transfer-cone `B_ORACLE` remains zero and `B_TOY` remains zero. R1D,
the modular reductive Zariski-closure predicate, derived isogenies, actual
level compatibility, and downstream honest-target fields remain open.

**Checks passed.** `/private/tmp/ModularAdjointIntegralModelProbe.lean`, direct
focused `lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`,
and `git diff --check`. No focused build, broad build, audit-root build, global
report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** The exact source-boundary representation and its internal
selection passed on the first proof representation. M1 remains open and no
completion marker is created. The next cycle must rescan R1B, R1C, R1D, and
the remaining R1E/M1 inventory rather than extending this integral-model
neighborhood.

---

## Invocation checkpoint — integral adjoint quotient advances level compatibility (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The modular R1B literal bridge already
feeds the public residual carrier, while its remaining generic migration is
broad. R1C has the rational represented adjoint quotient but had not yet
carried its integral extension. R1D still requires a larger genuine
moduli/reciprocity cone. In R1E, the modular good-cover constructor still asked
the caller for hyperspecial-level containment, making the integral R1C
quotient the shortest direct production edge.

**Mathematical progress.** `IntegralModelAtP.map_hyperspecialLevel_le` proves
that an actual morphism between integral models maps the source hyperspecial
level into the target hyperspecial level whenever its generic-fibre square is
the given rational morphism. The proof is functoriality of represented points
through scalar extension and the two generic-fibre comparisons.

**Source boundary advanced.** The former adjoint-model-only input is sharpened
to `SGA3StandardPGL2IntegralQuotientExistence`: SGA 3 Exposé XXII,
Corollaire 4.3.2 supplies the actual reductive standard `PGL₂/ℤ_(p)` model,
an integral extension of `GL₂ → PGL₂`, and its generic-fibre commuting
square. This is semantically prior to level containment and contains no level,
Shimura-model, or transfer conclusion. `standardLevelCompatibility` derives
the old caller proposition, and the source text of
`correctedGoodHodgeCoverSourceData` no longer has a `levelCompatibility`
parameter.

**A/B/C classification.** Rule **B**, exact classical central-quotient input
on the already constructed actual groups and standard cover model. No semantic
oracle or conclusion-shaped level assertion was added.

**Checks and build boundary.** `/private/tmp/ModularLevelCompatibilityProbe.lean`
passes, and direct focused `lake env lean` on
`RequestProject/Conditional/CorrectedHodgeCoverSourceData.lean` passes. The
importing modular consumer genuinely requires a fresh focused `.olean` for
that module, so exactly one focused build request is left and the cycle stops.
No broad build, audit-root build, global report, R6/R7 regression, or retired
semantic harness ran.

**Outcome.** The named dependency `caller_modular_level_compatibility` is
advanced but not yet recorded as retired until the direct consumer elaborates
against the refreshed dependency. M1 remains open and no completion marker is
created.

---

## Invocation checkpoint — caller modular level compatibility retired (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public residual carrier, while its remaining generic
semantic migration is broad. R1C's integral adjoint quotient had a fresh
focused dependency build and one pending direct consumer. R1D still requires
the larger moduli/reciprocity cone needed for honest canonicity. The remaining
R1E/M1 reductive-closure, derived-isogeny, target, and canonical-model fields
all require more mathematics than consuming the completed R1C edge.

**Dependency retired.** The direct production consumer
`ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` elaborates
without a caller-supplied hyperspecial-level containment. Its
`levelCompatibility` field is filled by `standardLevelCompatibility`, which
derives containment from the actual integral `GL₂ → PGL₂` quotient and its
generic-fibre commuting square. Thus
`caller_modular_level_compatibility` is eliminated from the actual modular
good-cover path.

**A/B/C classification.** Rule **B**, SGA 3 Exposé XXII, Corollaire 4.3.2.
The retained source input is the semantically prior integral central quotient
on the fixed actual groups and models; it contains no level assertion,
Shimura model, canonical-model predicate, or transfer conclusion.

**Boundary metrics.** Modular-path `B_SEM` is strictly reduced by removal of
the caller-selected level proposition. `B_SRC` is unchanged from the preceding
checkpoint because the exact integral-quotient theorem was already recorded;
transfer-cone `B_ORACLE` remains zero and `B_TOY` remains zero. R1D, the
modular reductive Zariski-closure predicate, derived isogenies, and downstream
honest-target fields remain open.

**Check passed.** Direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` against
the refreshed `CorrectedHodgeCoverSourceData.olean`. No broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Attempts.** One direct consumer check was required and passed. The named
consumer is unblocked, so this cycle stops rather than extending the integral
quotient neighborhood. M1 remains open and no completion marker is created.

---

## Invocation checkpoint — actual modular adjoint carrier build prerequisite (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The modular R1B literal predicates and
represented R1C quotient are already constructed. The remaining generic R1B
migration is broader; R1D still lacks an honest moduli/reciprocity
characterization; and R1E's reductive-closure and universal-derived-isogeny
inputs need missing algebraic structure. The selected R1C edge was the actual
semantic carrier itself: `ActualShimuraDatum` could not represent the existing
modular `PGL₂` datum without first supplying an unrelated later good-cover
derived-isogeny family.

**Semantic correction advanced.** `ActualShimuraDatum` now contains exactly
one represented group and datum with its literal Shimura and adjoint
abelian-type proofs. Cover groups, cover data, derived subgroups, and Vasiu
6.5.1.1(b)'s universal isogeny family remain where they belong, in
`CorrectedGoodHodgeCoverSourceData`. The modular literal-semantics module now
constructs `actualAdjointDatum` directly from represented `PGL₂`, the actual
quotient, literal SV1/SV2/SV3, and the computed reflex-field operation, and
routes its Target-M residual boundary through that actual value.

**A/B/C classification.** Internal carrier correction and construction from
already proved literal modular semantics. No new source theorem, oracle,
canonical-model claim, or transfer conclusion was added.

**Check and exact build boundary.** Direct focused `lake env lean` on
`RequestProject/Vasiu/ActualShimuraDatum.lean` passes, and `git diff --check`
passes. The importing modular consumer genuinely requires a fresh focused
`.olean` for `RequestProject.Vasiu.ActualShimuraDatum`, so exactly one focused
build request is left and the cycle stops. No broad build, audit-root build,
global report, R6/R7 regression, or retired semantic harness ran.

**Outcome.** The dependency
`good_cover_prerequisite_for_actual_datum` is advanced but not recorded as
retired until the modular PGL₂ constructor and its direct
`TargetMResidualBoundary` consumer elaborate against the refreshed dependency.
M1 remains open and no completion marker is created.

---

## Invocation checkpoint — actual modular adjoint carrier consumed (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The R1B modular literal predicates,
represented quotient, and separating witness are already constructed; the
remaining generic R1B migration is broader. R1D still needs an honest
canonical-model characterization and its exact classical existence input.
R1E/M1 still has the larger mixed cone of reductive-closure,
universal-derived-isogeny, canonical-model, model-geometry, and transfer-data
fields. The selected R1C edge had the best named-dependency/effort ratio
because the corrected actual carrier had already passed its focused build and
its direct modular consumer was ready to elaborate.

**Named dependency retired.** The focused check
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` passes
against the refreshed `ActualShimuraDatum` dependency. Consequently
`ModularCurveLiteralSemantics.actualAdjointDatum` constructs the actual
represented `PGL₂` datum without any good-Hodge-cover input, and
`targetMResidualBoundary` consumes that value directly. The dependency
`good_cover_prerequisite_for_actual_datum` is therefore retired from this
public residual path.

**A/B/C classification.** Internal semantic construction from the already
proved literal modular SV predicates, represented adjoint quotient, and
computed reflex field. No new source theorem, oracle, canonical-model claim,
or transfer conclusion was introduced.

**Outcome.** R1C advances by removing a misplaced later R1E prerequisite from
the actual semantic carrier. R1D, the remaining R1E/M1 inputs, and the honest
nondegenerate transfer witness remain open. No broad build, audit-root build,
global report, R6/R7 regression, or retired semantic harness ran, and no M1
completion marker is created.

---

## Invocation checkpoint — actual spine boundary fixed by datum (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The modular R1B literal predicates and
represented R1C quotient already feed the public residual carrier, while the
remaining generic R1B migration is broad. R1C's remaining quotient facts are
admissible actual-object source inputs. R1D still lacks the honest
moduli/reciprocity characterization required for canonicity. The remaining
modular R1E assumptions require substantial new group-scheme or integral
closure mathematics. The smallest public dependency-retirement edge was the
second caller-selected `ShimuraDatumBoundary` accepted alongside an already
actual `ActualShimuraDatum` by `ActualTargetMSpineInput`.

**Named dependency retired.** `ActualTargetMSpineInput` is now indexed by
`D : ActualShimuraDatum`, `E`, and model geometry over `D.toBoundary`. Its
Hodge cover, corrected preabelian data, residual boundary, and downstream
spine input all use `D.toBoundary` definitionally. A caller can no longer
choose an unrelated `S : ShimuraDatumBoundary` beside `D`; the named public
dependency `caller_shimura_boundary_beside_actual_datum` is eliminated.
Production attachment and Hodge-Method-I source signatures were migrated to
the corrected index, as were the focused R1/R2/R3/R7 fixtures.

**A/B/C classification.** Internal semantic indexing correction. No new
source theorem, caller-selected equality, oracle, canonical-model claim, or
transfer conclusion was introduced.

**Check and exact build boundary.** Direct focused `lake env lean` on
`RequestProject/Vasiu/TargetMSpine.lean` passes. Its importing production
modules require a fresh focused `TargetMSpine.olean`, so exactly one focused
build request is left for `RequestProject.Vasiu.TargetMSpine`; downstream
source checks are deferred to the next cycle. No broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One direct dependent-index representation passed. R1D, the
embedding boundary, remaining R1E/M1 inputs, and the honest nondegenerate
transfer witness remain open, so no M1 completion marker is created.

---

## Invocation checkpoint — caller modular derived-isogeny family retired (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The modular R1B literal bridge already
feeds the public carrier, while the remaining generic vocabulary migration is
broad. R1C's remaining quotient facts are accepted narrow actual-object source
inputs. R1D still requires a non-vacuous moduli/reciprocity characterization.
In R1E, the modular good-cover constructor still asked its caller to choose
every morphism in the Va3 6.5.1.1(b) universal derived-isogeny family, so this
was the shortest named public dependency-retirement edge.

**Named dependency retired.** `VasiuTheorem6511b` states the exact
proposition-valued existence theorem: for every actual abelian-type
realization of the fixed modular adjoint datum, there exists an actual central
isogeny from the constructed modular `SL₂`. The modular
`correctedGoodHodgeCoverSourceData` constructor now selects each morphism
internally with classical choice. Its caller no longer chooses the family.

**A/B/C classification.** Rule **B**, exact citation Vasiu, *Integral
canonical models of Shimura varieties of preabelian type*,
arXiv:math/0307098, Theorem 6.5.1.1(b). The retained theorem is indexed by the
already constructed `SL₂`, literal modular adjoint datum, and actual
abelian-type realizations. It contains no integral model, canonical model, or
transfer conclusion.

**Boundary metrics.** Modular-path semantic choice is strictly reduced by
removal of `caller_modular_derived_isogeny_family`; the same mathematical
source dependency remains as one proposition-valued `B_SRC` theorem.
Transfer-cone `B_ORACLE` remains zero and `B_TOY` remains zero. R1D, the
reductive Zariski-closure predicate, and downstream honest-target fields remain
open.

**Checks passed.** `/private/tmp/ModularDerivedIsogenySourceProbe.lean`, direct
focused `lake env lean` on
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, and
`git diff --check`. No focused module build, broad build, audit-root build,
global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One mathematical representation passed. The earlier probe
invocations only resolved stale-import visibility and did not reach a distinct
proof representation. M1 remains open and no completion marker is created.

---

## Invocation checkpoint — modular reductive-closure probe build prerequisite (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The literal modular R1B bridge is already
connected to the public actual carrier, while its remaining generic migration
is broad. R1C's remaining quotient fact is an accepted actual-object source
input and retires no further caller choice. R1D still lacks the non-vacuous
moduli or reciprocity characterization needed for honest canonicity. In R1E,
the fixed modular good-cover constructor has one remaining non-source caller
proposition: reductivity of the Zariski closure for the constructed standard
rank-two lattice. This is the smallest dependency directly consumed by
`correctedGoodHodgeCoverSourceData` and is prerequisite to every honest modular
transfer instance.

**Selected mathematical representation.** The scratch probe
`/private/tmp/ModularReductiveClosureProbe.lean` specializes the good-embedding
semantics to the actual modular context. Its reductive-closure clause is
indexed by the constructed `GL₂(ℚ)` action, the standard lattice, and the
actual represented reductive `GL₂/ℤ_(p)` source theorem; its good-embedding
clause records the same actual context and the rank-two numerical hypothesis
of Va3 Corollary 5.8.6. The intended direct constructor then has no separate
caller-chosen closure proposition.

**Exact build boundary.** The probe stopped before theorem elaboration because
the available `RequestProject.Vasiu.ModularCurveLiteralSemantics` olean does
not expose the current `ModularCurveGoodLattice`, standard integral-model, and
source-theorem declarations. Exactly one focused build request is left for
that module. No production proof edit, broad build, audit-root build, global
report, R6/R7 regression, or retired semantic harness ran.

**Outcome.** The dependency is advanced to one explicit standard-context
representation, but it is not retired until the probe and direct production
constructor elaborate against the refreshed focused dependency. `B_ORACLE`
and `B_TOY` remain zero; R1D and the downstream honest-target fields remain
open. One proof representation was attempted, and M1 is not claimed.

---

## Invocation checkpoint — caller modular reductive closure retired (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the actual residual carrier, and its remaining generic migration
is broader. R1C's represented `PGL₂`, quotient, centre/kernel, adjoint datum,
reflex field, and integral quotient are already constructed or narrow
actual-object source inputs. R1D still requires the larger non-vacuous
moduli/reciprocity characterization before canonical-model existence can be
used honestly. R1E's fixed modular good-cover constructor had one remaining
non-source caller proposition, so the standard rank-two reductive-closure edge
had the best named-dependency-retirement/effort ratio.

**Named dependency retired.** `StandardModularReductiveClosureAtP` and
`StandardModularGoodEmbeddingAtP` fix both Vasiu goodness predicates at the
constructed modular symplectic representation and standard lattice. The
internally selected `standardModularEmbeddingBoundary` derives both fields
from the actual standard `GL₂/ℤ_(p)` reductivity theorem and `p ≥ 5`.
`correctedGoodHodgeCoverSourceData` no longer accepts a caller-selected
`GoodEmbeddingBoundary`, reductive-closure proposition, or Corollary 5.8.6
instance. Thus `caller_modular_reductive_zariski_closure` is eliminated from
the modular good-Hodge-cover constructor.

**A/B/C classification.** The semantic specialization and deductions are
internal. The only mathematical source input used for the integral closure is
the existing narrow Rule-B theorem `SGA3StandardGL2Reductivity`, cited to SGA 3
Exposé XXII §1.13 and Exposé XXIII §3.5 and indexed by the fixed represented
standard `GL₂/ℤ_(p)`. No canonical model, target model, or transfer conclusion
was added.

**Complete R1E/M1 dependency inventory.** For the modular
`CorrectedGoodHodgeCoverSourceData`, CONSTRUCTED fields are `five_le_p`,
`adjointGroup`, `totallyRealField`, `simpleAdjointGroupOverF`,
`isWeilRestriction`, `coverGroup`, `coverDatum`, `adjointIsShimuraPair`,
`adjointIsAdjointAbelianType`, `coverIsShimuraPair`, `coverIsHodgeType`,
`coverToAdjoint`, `coverToAdjoint_mapsDatum`, `coverCentre`,
`coverCentre_isCentral`, `coverDerived`, `reflexFieldCompatibility`,
`goodLatticeContext`, `goodLatticeAtP`, `goodEmbeddingAtP`, and
`levelCompatibility`. NARROW_B_SRC fields or construction inputs are
`coverToAdjoint_isCentralQuotient`, `derivedIsogeny`, `coverIntegralModel`,
`adjointIntegralModel`, and `adjointIntegralModel_genericFibreReductive`.
There are no MISSING fields in this modular good-cover constructor.

For the surrounding semantics, `ShimuraDatumBoundary` is CONSTRUCTED on the
modular path; `GoodEmbeddingBoundary` is now CONSTRUCTED; in
`ModelGeometryBoundary`, `finiteMapFunctoriality` is NARROW_B_SRC while
`genericShimuraVariety` remains MISSING pending R1D. For a nondegenerate
`CorrectedPreabelianTransferData`, CONSTRUCTED fields are `hodgeCover` and, on
the modular reflex-field specialization, `toricReflexField_le_adjoint`.
MISSING fields are `targetGroup`, `targetDatum`, `targetIsShimuraPair`,
`targetToBase`, `targetToBase_mapsDatum`, `targetDerived`, `baseDerived`,
`derivedIsogeny`, `derivedIsogeny_commutes`,
`derivedIsogeny_isCentralIsogeny`, `targetIntegralModel`,
`levelCompatibility`, `coverDerivedIdentification`,
`coverDerivedIdentification_isIso`, `targetToCover`,
`targetToCover_mapsDatum`, `targetToCover_derived_commutes`,
`targetToCover_derived_isCentralIsogeny`,
`targetToCover_levelCompatibility`, `baseReflexField_le`, `basePrime`,
`targetPrime`, `targetPrime_liesOver`, `baseModel`, `baseModel_isICM`,
`baseTower`, `coverModel`, `coverGenericToBaseModel`, `coverNormalization`,
`coverNormalization_over`, `coverNormalization_isNormalization`,
`coverModel_proEtale`, and `coverModel_isICM`. Their eventual exact classical
existence, functoriality, and canonical-model suppliers may be NARROW_B_SRC,
but they remain MISSING until indexed by an honest target; none is classified
as constructed merely because the abstract transfer kernel can consume it.

**Boundary metrics.** Modular-path `B_SEM` strictly decreases: the caller no
longer chooses the good-embedding vocabulary or its reductive-closure truth.
`B_SRC` is unchanged because standard `GL₂` reductivity was already recorded;
transfer-cone `B_ORACLE` remains zero and `B_TOY` remains zero. R1D and the
nondegenerate target-side fields above remain open.

**Checks passed.** `/private/tmp/ModularReductiveClosureProbe.lean`, direct
focused `lake env lean` on
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, and
`git diff --check`. No focused build, broad build, audit-root build, global
report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One mathematical representation passed after the previously
requested focused dependency refresh. The named consumer is unblocked, so the
cycle stops rather than extending the good-lattice neighborhood. M1 remains
open and no completion marker is created.

---

## Invocation checkpoint — distinct modular toric target core (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** The fixed modular R1B bridge already feeds
the public carrier, while its remaining generic migration is broad. R1C has
the represented quotient, kernel/centre, adjoint datum, and computed reflex
field; its remaining quotient facts are narrow actual-object source inputs.
R1D still needs a non-vacuous moduli/reciprocity characterization before a
canonical-model existence theorem can be used honestly. The R1E/M1 inventory
showed that the absence of any target distinct from the Hodge cover blocks all
target-side fields of `CorrectedPreabelianTransferData`, so the distinct target
core had the best direct-consumer/effort ratio.

**Mathematical progress.** `ModularCurveToricTarget.lean` constructs the actual
represented group `GL₂ × Gₘ`, its projection to the modular `GL₂` cover, its
composite map to represented `PGL₂`, and the real Deligne morphism obtained by
pairing the actual modular `h` with the trivial central-torus morphism. The
projection of that product morphism is proved equal to the actual modular `h`.
Two distinct rational points with the same cover image prove that this target
is not the already-known cover in disguise. The kernel of the actual pair of
characters `(det, torus-coordinate)` constructs the intended
`SL₂ × {1}` closed subgroup.

**Direct semantic edge advanced.** The literal modular datum type now has a
`target` case. Its `IsShimuraPair` clause fixes the represented product, the
constructed product Hodge morphism through its proved projection equation, the
existing literal SV1/SV2/SV3 and polarization, and reductivity of the fixed
product. `MapsDatum` fixes the target-to-cover and target-to-adjoint maps.
The theorems `target_isShimuraPair`, `targetToCover_mapsDatum`, and
`targetToAdjoint_mapsDatum` have exactly the types of the corresponding public
`CorrectedPreabelianTransferData` fields.

**A/B/C classification.** The group, maps, Hodge morphism, nondegeneracy
witness, and derived closed subgroup are internal constructions. Source
inspection found SGA 3 Exposé XIX, Definition 2.7 for the intrinsic definition
of reductivity, but not an exact theorem identifying the repository's custom
split-root-datum predicate on this represented product. Product reductivity is
therefore Rule C / MISSING, not `B_SRC`: the smallest next lemma is to combine
the existing split data for `GL₂` and `Gₘ` into split data for their product.

**Verification and exact build boundary.** Both
`/private/tmp/ModularToricTargetProbe.lean` and focused
`lake env lean RequestProject/Vasiu/ModularCurveToricTarget.lean` pass, and
`git diff --check` passes. The importing literal-semantic consumer requires a
fresh `ModularCurveToricTarget.olean`, so exactly one focused build request is
left for `RequestProject.Vasiu.ModularCurveToricTarget`. No broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Outcome and next dependency.** `caller_honest_modular_target_semantics` is
advanced but not retired until the direct literal consumer elaborates and the
constructed target fields are assembled into an actual
`CorrectedPreabelianTransferData`. The next mathematical edge is the explicit
identification of the constructed kernel with the cover `SL₂`, followed by
the derived-map commuting/isogeny fields. M1 remains open and no completion
marker is created.

---

## Invocation checkpoint — modular target derived image constructed (2026-08-27, newest authoritative)

**Mandatory frontier comparison and switch.** R1B's literal modular bridge is
already connected to the actual carrier; R1C's represented adjoint objects are
constructed or narrow actual-object source inputs; and R1D remains the larger
canonical-model cone. R1E's fixed target product initially offered the shortest
edge through product reductivity. Three materially different proof
representations exposed the same custom-predicate obstruction: direct Hopf
simplification, rank-three torus precomposition, and factorwise coordinate
comparison all require substantial new tensor/root-datum naturality before the
generation clause can be reached. Per the anti-stagnation rule that local
theorem was stopped, not replaced by a source oracle, and the independent
target-derived identification edge was selected.

**Mathematical progress.** `ModularCurveToricTarget.coverDerivedEmbedding`
constructs the actual closed immersion `SL₂ × {1} → GL₂ × Gₘ` from the
modular determinant kernel and evaluation of the extra torus at its identity.
Its coordinate map is proved surjective. `derivedImage` is its actual
scheme-theoretic image, and the Hopf first isomorphism theorem constructs
`coverDerivedIdentification` together with
`coverDerivedIdentification_isIso` and the commuting inclusion square. These
are the exact mathematical contents of the corresponding
`CorrectedPreabelianTransferData` fields; no caller-chosen equality or
isomorphism is stored.

**A/B/C classification.** Rule **C**, proved internal mathematics. No B_SRC
statement, semantic oracle, canonical-model assertion, or transfer conclusion
was introduced. Equality with the independently constructed character kernel
can be proved later if a direct consumer requires that presentation; it is not
used to delay the actual derived-image identification.

**Verification and exact build boundary.** The scratch image construction and
direct focused `lake env lean RequestProject/Vasiu/ModularCurveToricTarget.lean`
pass, `git diff --check` passes, and the changed production file contains no
`sorry`, `admit`, or custom axiom. The importing direct consumer requires a
fresh `RequestProject.Vasiu.ModularCurveToricTarget.olean`, so exactly one
focused build request is left and the cycle stops. No broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Outcome.** `caller_modular_target_derived_isogeny` is advanced but not yet
recorded as retired until the refreshed direct consumer elaborates with the
constructed image, isomorphism, and induced maps. Product reductivity, R1D,
target integral data, and the later canonical-model cone remain open. M1 is
not claimed and no completion marker is created.

## Invocation checkpoint — caller target-derived object and identification retired (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's modular literal bridge is already on
the actual carrier, while its generic migration is broader and product
reductivity has reached the three-representation stop rule. R1C's remaining
quotient facts are accepted narrow actual-object source inputs. R1D still
requires a non-vacuous moduli/reciprocity characterization. R1E had the
shortest direct retirement edge because the constructed modular
`SL₂ × {1} → GL₂ × Gₘ` closed immersion and its fresh focused build were
already available to `CorrectedPreabelianTransferData`.

**Named dependency retired.** `CorrectedPreabelianTransferData` no longer asks
its caller to choose `targetDerived`, `coverDerivedIdentification`, or
`coverDerivedIdentification_isIso`. It now carries the semantically prior
actual morphism `coverDerivedEmbedding` and its proved coordinate
surjectivity. The target derived subgroup is its scheme-theoretic image, and
the Hopf first isomorphism theorem constructs the cover identification and
its isomorphism proof internally. The existing APIs `D.targetDerived`,
`D.coverDerivedIdentification`, and
`D.coverDerivedIdentification_isIso` are derived definitions/theorems, so all
transfer consumers remain indexed by the constructed objects.

**A/B/C classification.** Rule **C**, internal represented Hopf algebra
mathematics. No classical source theorem, datum predicate, integral model,
canonical model, or transfer conclusion was added. The new caller input is an
actual closed immersion into the target, semantically prior to its image and
strictly weaker than choosing both the subgroup and an isomorphism to it.

**Verification.** `/private/tmp/ModularDerivedConsumerProbe.lean` checked the
generic image/first-isomorphism construction up to the stale modular import;
direct focused `lake env lean` on
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` passes
after migrating its actual trivial probe. The final proof representation uses
only the two algebra-hom scalar compatibility equations. `git diff --check`
passes. No broad build, audit-root build, global report, R6/R7 regression, or
retired semantic harness ran.

**Exact build boundary.** The importing modular literal-semantics consumer
requires a fresh focused `.olean` for
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`. Exactly
one `.codex-runs/FOCUSED_BUILD_REQUEST` is recorded and the cycle stops. The
named dependency `caller_modular_target_derived_isogeny` is retired from the
public carrier; product reductivity, the target-to-base derived isogeny,
target integral data, R1D, and the canonical-model cone remain open. M1 is not
claimed and no completion marker is created.

---

## Invocation checkpoint — caller target reflex prime and lies-over witness retired (2026-08-27, newest authoritative)

**Mandatory project-level rescan and switch.** R1B's literal modular
SV1/SV2/SV3 bridge already feeds the public actual carrier, while its remaining
generic migration is broad. R1C's represented `PGL₂`, quotient, centre/kernel,
adjoint datum, reflex field, and integral quotient are constructed or narrow
actual-object source inputs. R1D remains the larger moduli/reciprocity and
canonical-model cone. The first R1E candidate, the standard integral model of
`GL₂ × Gₘ`, was rejected before editing because it depends on the same product
reductivity theorem already stopped after three representations. The
independent arithmetic edge had the best retirement/effort ratio:
`CorrectedPreabelianTransferData` still asked every caller to choose the target
reflex prime and its contraction proof.

**Named dependency retired.** `CorrectedPreabelianTransferData` no longer has
the fields `targetPrime` or `targetPrime_liesOver`. From the retained actual
inclusion `baseReflexField_le` and actual `basePrime`,
`ReflexPrimeDatum.lift` constructs a target prime by the going-up/lying-over
theorem for the finite integral extension of rings of integers.
`CorrectedPreabelianTransferData.targetPrime` and
`targetPrime_liesOver` are now derived definitions/theorems consumed unchanged
by the finite quadruple maps, localization, base change, and the Va3 transfer
kernel. Thus `caller_target_prime_and_liesover` is eliminated globally from
the public transfer carrier, not merely hidden by a modular wrapper.

**A/B/C classification.** Rule **C**, internal established commutative algebra.
The induced ring-of-integers map was already proved module-finite; Mathlib's
going-up theorem for integral extensions supplies the prime above. No B_SRC
input, source oracle, model, canonical-model assertion, or transfer conclusion
was introduced. In the reflexive concrete probe the selector preserves the
same prime and the equality of prime records induces the actual equivalence of
their local rings.

**Boundary metrics.** Public-path actual caller choice strictly decreases by
two carrier fields. `B_SRC` is unchanged; transfer-cone `B_ORACLE` remains zero;
`B_TOY` remains zero. Product reductivity, target-to-base derived central
isogeny, target integral data, R1D, and the honest target/model package remain
open, so R1E and M1 are not declared complete.

**Checks passed.** `/private/tmp/ReflexPrimeLiftProbe.lean`,
`/private/tmp/ReflexPrimeEqProbe.lean`, direct focused
`lake env lean RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`,
and `git diff --check`. The direct check also repairs the stale
`BialgHom.commutes` coercion reported by the preceding focused-build failure.
No broad build, audit-root build, global report, R6/R7 regression, or retired
semantic harness ran.

**Attempts and exact build boundary.** One mathematical representation—finite
integrality followed by going up—passed. Subsequent iterations only resolved
dependent equality of prime-localization types in the existing concrete probe.
Importing modular/Target-M consumers now require a fresh focused `.olean` for
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; exactly one
`.codex-runs/FOCUSED_BUILD_REQUEST` is recorded and the cycle stops. No M1
completion marker is created.

---

## Invocation checkpoint — caller target-to-cover inverse square retired (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the actual carrier, and its remaining generic migration is
broad. R1C's represented quotient, centre/kernel, adjoint datum, and reflex
field are constructed or narrow actual-object source inputs. R1D remains the
larger non-vacuous moduli/reciprocity and canonical-model cone. R1E had the
best direct-retirement ratio: `CorrectedPreabelianTransferData` still asked
the caller for the final inverse-identification square used by
`targetToCoverFiniteMap`.

**Named dependency retired.** The carrier field
`targetToCover_derived_commutes` is removed. It is replaced by the strictly
weaker, semantically prior actual-morphism square
`targetToCover_coverDerivedEmbedding_commutes`, which says only that the
finite comparison sends the given cover-derived closed immersion to the
cover-derived inclusion. The theorem `targetToCover_derived_commutes` is now
derived internally: the Hopf first-isomorphism factorization is composed with
its canonical inverse, and associativity plus the inverse law gives the exact
derived-group square consumed by `targetToCoverFiniteMap`.

**Source classification and metrics.** Rule **C**, internal represented Hopf
algebra mathematics. Va3 Remark 3.2.7(10) and the finite-map vocabulary of
Va3 §2.4 motivate the square, but no new source theorem is retained.
Public-path caller freedom strictly decreases because a conclusion-shaped
inverse-isomorphism equality is replaced by an equality on the actual
semantically prior immersion. `B_SRC` is unchanged; transfer-cone `B_ORACLE`
remains zero and `B_TOY` remains zero. R1D, product reductivity, the
target-to-base derived central isogeny, target integral data, and the honest
model package remain open, so R1E and M1 are not complete.

**Checks passed.** `/private/tmp/TargetCoverDerivedSquareProbe.lean`, direct
focused `lake env lean` on
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`, and
`git diff --check`. The focused module includes and elaborates the direct
`targetToCoverFiniteMap` consumer. No broad build, audit-root build, global
report, R6/R7 regression, or retired semantic harness ran.

**Attempts and exact build boundary.** One mathematical representation—cancel
the canonical Hopf first-isomorphism by composing with its inverse—passed;
subsequent changes only corrected associativity and the existing trivial
probe's coordinate coercion. Importing modular/Target-M consumers require a
fresh focused `.olean` for
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; exactly one
`.codex-runs/FOCUSED_BUILD_REQUEST` is recorded and the cycle stops. The named
dependency `caller_target_to_cover_derived_commutes` is retired globally from
the public transfer carrier. No M1 completion marker is created.

---

## Invocation checkpoint — represented isomorphism central-isogeny construction (2026-08-27, newest authoritative)

**Mandatory frontier comparison.** R1B's remaining generic migration is broad,
and the fixed product-reductivity proof remains stopped after three materially
different representations. R1C's quotient, centre/kernel, adjoint datum, and
reflex field are constructed or accepted narrow actual-object source inputs.
R1D remains the larger moduli/reciprocity and canonical-model cone. R1E had the
smallest direct retirement edge: `CorrectedPreabelianTransferData` still asked
its caller to prove that the inverse of its internally constructed
derived-group isomorphism is a central isogeny.

**Mathematical progress.** `AffineGroupHopf.Hom.IsIsomorphism.isCentralIsogeny`
proves that every represented affine-group isomorphism is a central isogeny.
Coordinate bijectivity carries the target augmentation ideal onto the source
augmentation ideal, so the actual kernel equals the actual trivial closed
subgroup. Its centrality, finiteness, and flatness follow from the existing
proved trivial-subgroup theorems, while coordinate bijectivity gives fppf
surjectivity.

**Direct consumer advanced.** The source carrier no longer stores
`targetToCover_derived_isCentralIsogeny`; the theorem of that name is now
derived internally from `coverDerivedIdentification_isIso` and remains the
exact value consumed by `targetToCoverFiniteMap`. The named dependency is not
yet recorded as retired because the importing carrier check requires a fresh
`.olean` for the changed focused morphism-properties module.

**A/B/C classification.** Rule **C**, internal represented Hopf-algebra
mathematics. No B_SRC theorem, semantic oracle, model, canonical-model claim,
or transfer conclusion was introduced.

**Checks and exact build boundary.** The scratch proof
`/private/tmp/IsomorphismCentralIsogenyProbe.lean` and direct focused
`lake env lean RequestProject/Concrete/AffineGroupMorphismProperties.lean`
pass. Exactly one focused build request is left for
`RequestProject.Concrete.AffineGroupMorphismProperties`; no broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Attempts.** One mathematical representation was used. A failed bundled
structure rewrite was resolved by transporting the proved kernel equality
separately across centrality, finiteness, and flatness. M1 remains open and no
completion marker is created.

---

## Invocation checkpoint — caller target-to-cover central-isogeny proof retired (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is broad, and the fixed product-reductivity theorem remains stopped after three
materially different representations. R1C's represented quotient, kernel and
centre, adjoint datum, reflex field, and integral quotient are constructed or
accepted narrow actual-object source inputs. R1D remains the larger
moduli/reciprocity and canonical-model cone. After the focused morphism-module
build succeeded, R1E had the best direct-retirement ratio because its transfer
carrier had one pending consumer check for the internally proved isomorphism
central-isogeny theorem.

**Named dependency retired.** `CorrectedPreabelianTransferData` has no field
`targetToCover_derived_isCentralIsogeny`. The theorem of that name is derived
from the internally constructed inverse
`coverDerivedIdentification_isIso.inv` by
`AffineGroupHopf.Hom.IsIsomorphism.isCentralIsogeny`, and
`targetToCoverFiniteMap` consumes it directly. Thus
`caller_target_to_cover_derived_iscentralisogeny` is eliminated from the
public transfer carrier.

**A/B/C classification.** Rule **C**, internal represented Hopf-algebra
mathematics. No B_SRC theorem, semantic oracle, target model, canonical-model
assertion, or transfer conclusion was added.

**Boundary metrics.** Public-path caller freedom strictly decreases by one
conclusion-shaped proof field. `B_SRC` is unchanged; transfer-cone `B_ORACLE`
remains zero and `B_TOY` remains zero. Product reductivity, the independent
target-to-base derived central isogeny, target integral data, R1D, and the
honest model package remain open, so R1E and M1 are not complete.

**Check passed.** Direct focused
`lake env lean RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`
against the refreshed `AffineGroupMorphismProperties.olean`. The check includes
the direct `targetToCoverFiniteMap` consumer. No broad build, audit-root build,
global report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One direct consumer check was required and passed. The named
consumer is unblocked, so the cycle stops rather than extending this branch.
No M1 completion marker is created.

---

## Invocation checkpoint — base adjoint derived group fixed internally (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, while its remaining generic migration
is broad. R1C's represented quotient, kernel/centre, adjoint datum, reflex
field, and integral quotient are constructed or narrow actual-object source
inputs. R1D still requires the larger non-vacuous moduli/reciprocity and
canonical-model cone. R1E had the best immediate retirement ratio because
`CorrectedPreabelianTransferData` still let callers choose the base derived
closed subgroup and separately assert that the actual target-to-base
restriction landed in it.

**Complete modular adapter inventory.** For
`CorrectedGoodHodgeCoverSourceData`, the fields `five_le_p`, `adjointGroup`,
`totallyRealField`, `simpleAdjointGroupOverF`, `isWeilRestriction`,
`coverGroup`, `coverDatum`, the four Shimura/Hodge predicates,
`coverToAdjoint`, `coverToAdjoint_mapsDatum`, `coverCentre`,
`coverCentre_isCentral`, `coverDerived`, `reflexFieldCompatibility`,
`goodLatticeContext`, and `levelCompatibility` are **CONSTRUCTED** on the
modular path. `coverToAdjoint_isCentralQuotient`, `derivedIsogeny`,
`goodLatticeAtP`, `goodEmbeddingAtP`, `coverIntegralModel`,
`adjointIntegralModel`, and
`adjointIntegralModel_genericFibreReductive` are constructed internally from
the exact narrow **NARROW_B_SRC** inputs already recorded for SGA 3, Vasiu
6.5.1.1(b), and Vasiu Corollary 5.8.6. No field of the modular good-cover
carrier remains **MISSING**.

For `CorrectedPreabelianTransferData`, `hodgeCover`, `targetGroup`,
`targetDatum`, `targetToBase`, `targetToBase_mapsDatum`,
`coverDerivedEmbedding`, `coverDerivedEmbedding_isClosedImmersion`, the base
derived subgroup and its landing theorem, `targetToCover`,
`targetToCover_mapsDatum`, `targetToCover_coverDerivedEmbedding_commutes`,
`toricReflexField_le_adjoint`, `baseReflexField_le`, and the derived target
prime/lying-over declarations are **CONSTRUCTED** or have an existing concrete
modular supplier. `targetIsShimuraPair` is **MISSING** only in its fixed
product-reductivity clause. `derivedIsogeny_isCentralIsogeny` is **MISSING**
for the actual modular `SL₂ → PGL₂` restriction.
`targetIntegralModel`, `levelCompatibility`, and
`targetToCover_levelCompatibility` are **MISSING** and depend on the standard
product integral model/product reductivity. `basePrime` is **CONSTRUCTED** once
the rational reflex-field equalities are used. `baseModel`, `baseModel_isICM`,
and `baseTower` require the exact R1D canonical-model existence package and
are presently **MISSING** pending its narrow source statement.
`coverModel`, `coverGenericToBaseModel`, `coverNormalization`,
`coverNormalization_over`, `coverNormalization_isNormalization`,
`coverModel_proEtale`, and `coverModel_isICM` are likewise **MISSING** pending
the actual-object-indexed classical/GST existence package; their intended
classification is **NARROW_B_SRC**, but no conclusion-shaped boundary has
been introduced.

**Named dependency retired.** `CorrectedPreabelianTransferData` has no fields
`baseDerived` or `targetToBase_mapsDerived`. Its base derived group is the
whole actual adjoint group, and the landing theorem follows from its zero
defining ideal. The existing `derivedIsogeny` and commuting-square APIs consume
these constructed declarations unchanged. Thus
`caller_base_derived_and_landing` is eliminated from the public transfer
carrier.

**A/B/C classification.** Rule **C**, internal represented-group mathematics.
No B_SRC input, semantic oracle, target integral model, canonical-model claim,
or transfer conclusion was added.

**Boundary metrics.** Public-path `B_SEM` strictly decreases by removal of one
caller-selected semantic object and its landing assertion. `B_SRC` is
unchanged; transfer-cone `B_ORACLE` remains zero and `B_TOY` remains zero.
Product reductivity, the actual target-to-base central isogeny, target integral
data, R1D, and the honest model package remain open, so R1E and M1 are not
complete.

**Checks passed.** `/private/tmp/BaseDerivedWholeProbe.lean`, direct focused
`lake env lean RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`,
repository search for the removed structure-literal fields, and
`git diff --check`. No focused build, broad build, audit-root build, global
report, R6/R7 regression, or retired semantic harness ran.

**Attempts.** One mathematical representation was used; two local tactic
corrections only made zero-ideal membership explicit. The next project-level
rescan should compare the actual modular `SL₂ → PGL₂` central-isogeny
proof, the stopped product-reductivity cone, and R1D's exact canonical-model
source boundary. No M1 completion marker is created.

---

## Invocation checkpoint — derived-image central-isogeny transport build prerequisite (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, while its remaining generic migration
is broad. R1C's represented quotient, kernel/centre, adjoint datum, reflex
field, and integral quotient are constructed or accepted narrow actual-object
source inputs. R1D remains the larger non-vacuous moduli/reciprocity and
canonical-model cone. The product-reductivity route remains stopped after
three materially different representations. R1E therefore had the best
immediate ratio: replace the remaining central-isogeny assertion on the
internally constructed target-derived image by a theorem transported from the
semantically prior actual map out of modular `SL₂`.

**Mathematical progress.** In
`RequestProject/Concrete/AffineGroupMorphismProperties.lean`,
`kernel_comp_isomorphism_eq_transport` identifies the Hopf kernel of a map
precomposed by a represented-group isomorphism with transport of the original
kernel along the coordinate bialgebra equivalence.
`AffineGroupHopf.Hom.IsCentralIsogeny.of_comp_isomorphism` then proves that if
the precomposite is a central isogeny, the original map is a central isogeny.
Centrality is transported on algebra-valued points, finiteness and flatness
through the actual quotient-coordinate equivalence, and fppf surjectivity by
composition with the constructed inverse.

**Direct consumer advanced.** This is the exact missing internal theorem for
`CorrectedPreabelianTransferData`: its current image-level
`derivedIsogeny_isCentralIsogeny` premise can next be replaced by the
semantically prior actual composite from `hodgeCover.coverDerived` through the
target to the adjoint group, while the existing derived-image theorem and
`targetToBaseFiniteMap` consumer remain unchanged. The caller dependency is
not yet recorded as retired because that consumer migration requires the fresh
focused dependency artifact.

**A/B/C classification.** Rule **C**, internal represented Hopf-algebra and
functor-of-points mathematics. No B_SRC theorem, product-reductivity assertion,
integral model, canonical-model assertion, or transfer conclusion was added.

**Checks and exact build boundary.** `/private/tmp/CentralIsogenyIsoProbe.lean`
and direct focused
`lake env lean RequestProject/Concrete/AffineGroupMorphismProperties.lean`
pass; `git diff --check` passes. The next direct consumer requires a fresh
`RequestProject.Concrete.AffineGroupMorphismProperties.olean`, so exactly one
`.codex-runs/FOCUSED_BUILD_REQUEST` is recorded and the cycle stops. No broad
build, audit-root build, global report, R6/R7 regression, or retired semantic
harness ran.

**Attempts.** One mathematical representation—transport of the actual Hopf
kernel and quotient coordinates across the source isomorphism—passed. Product
reductivity, the R1D canonical-model cone, target integral data, and the honest
M1 model package remain open. No M1 completion marker is created.

---

## Invocation checkpoint — target-to-base image-level central-isogeny premise retired (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, while its remaining generic migration
is broad. R1C's represented quotient, kernel/centre, adjoint datum, reflex
field, and integral quotient are constructed or accepted narrow actual-object
source inputs. R1D remains the larger non-vacuous moduli/reciprocity and
canonical-model cone. The product-reductivity route remains stopped after
three materially different representations. R1E therefore retained the best
immediate retirement ratio: consume the already proved central-isogeny
transport theorem at the remaining public image-level premise.

**Named dependency retired.** `CorrectedPreabelianTransferData` no longer has
the field `derivedIsogeny_isCentralIsogeny`. It retains only
`coverDerivedToBase_isCentralIsogeny`, the semantically prior assertion on the
actual composite from the Hodge-cover derived group through the target to the
adjoint group. `derivedIsogeny_comp_coverDerivedIdentification` proves that
pulling the image-level restriction back along the Hopf first-isomorphism is
this actual composite, and the theorem `derivedIsogeny_isCentralIsogeny`
derives the image-level conclusion using
`AffineGroupHopf.Hom.IsCentralIsogeny.of_comp_isomorphism`.
`targetToBaseFiniteMap` consumes that derived theorem unchanged. Thus
`caller_target_to_base_derived_central_isogeny` is strictly replaced by a
smaller semantically prior actual-morphism input on the public transfer
carrier.

**A/B/C classification and metrics.** Rule **C**, internal represented
Hopf-algebra and functor-of-points mathematics. No B_SRC input, product
reductivity theorem, target integral model, canonical-model assertion, or
transfer conclusion was introduced. Public-path semantic freedom strictly
decreases at the constructed-image boundary; `B_SRC` is unchanged,
transfer-cone `B_ORACLE` remains zero, and `B_TOY` remains zero. Product
reductivity, target integral data, R1D, and the honest model package remain
open, so R1E and M1 are not complete.

**Checks and build boundary.** `/private/tmp/DerivedIsogenyConsumerProbe.lean`
identified the stale carrier artifact. The source-change representation was
validated by direct focused
`lake env lean RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`
passes, including `targetToBaseFiniteMap`, and `git diff --check` passes. No
broad build, audit-root build, global report, R6/R7 regression, or retired
semantic harness ran. The next importing modular probe requires a fresh
focused `.olean` for
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; exactly
one focused build request is recorded and the cycle stops.

**Attempts.** One mathematical representation was used; the failed checks
only corrected the existing trivial probe's stale image-level coordinate
annotations. No M1 completion marker is created.

---

## Invocation checkpoint — standard modular `SL₂ → PGL₂` source theorem (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is broad; R1C's represented quotient, kernel/centre, adjoint datum, and reflex
field already have concrete or narrow source suppliers; R1D remains the larger
moduli/reciprocity and canonical-model cone. The stopped product-reductivity
route was not retried. R1E had the best immediate ratio because the modular
transfer inventory still classified the actual `SL₂ → PGL₂` central
isogeny needed by `CorrectedPreabelianTransferData` as MISSING.

**Actual maps and source input.** `standardCoverDerivedToAdjoint` is the
constructed standard restriction of `GL₂ → PGL₂` to the determinant
kernel `SL₂`, factored through the internally fixed whole adjoint derived
subgroup. `targetCoverDerivedToAdjoint` is the same map written through the
distinct target `SL₂ → GL₂ × Gₘ → PGL₂`.
`targetCoverDerivedToAdjoint_eq_standard` proves these actual represented
morphisms equal from the product-projection square.

`SGA3StandardSL2AdjointCentralIsogeny` is the narrow actual-object-indexed
Rule-B theorem that the standard map is a central isogeny, cited exactly to
SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a), specialized to
the standard type-`A₁` root datum. It contains no target integral model,
Shimura model, normalization, or transfer conclusion.
`targetCoverDerivedToAdjoint_isCentralIsogeny` transports this theorem across
the proved equality and has exactly the mathematical type of the modular
`coverDerivedToBase_isCentralIsogeny` field.

**Boundary metrics and outcome.** The modular dependency is reclassified from
MISSING to NARROW_B_SRC, so the path advances. It is not recorded as retired
until a downstream modular `CorrectedPreabelianTransferData` constructor
consumes the supplier and ceases to request the assertion. `B_SRC` increases
by this one exact classical theorem; transfer-cone `B_ORACLE` remains zero and
`B_TOY` remains zero. Product reductivity, target integral data, R1D, and the
honest model package remain open. M1 is not claimed.

**Checks and exact build boundary.** `/private/tmp/ModularSL2PGL2Probe.lean`,
direct focused
`lake env lean RequestProject/Vasiu/ModularCurveToricTarget.lean`, and
`git diff --check` pass. The importing literal-semantics consumer requires a
fresh focused `.olean` for `RequestProject.Vasiu.ModularCurveToricTarget`, so
exactly one focused build request is recorded and the cycle stops. No broad
build, audit-root build, global report, R6/R7 regression, or retired semantic
harness ran.

**Attempts.** One mathematical representation passed; the only failed check
was dependent rewriting through the proof argument of `factorMap`, repaired
by coordinate extensionality. No M1 completion marker is created.

---

## Invocation checkpoint — modular `SL₂ → PGL₂` direct consumer build prerequisite (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, while its remaining generic migration
is broad. R1C's represented quotient, centre/kernel, adjoint datum, reflex
field, integral quotient, and standard derived central isogeny are constructed
or narrow actual-object source inputs. R1D remains the larger honest
moduli/reciprocity and canonical-model cone. R1E therefore had the best direct
ratio: consume the freshly built standard `SL₂ → PGL₂` theorem in the first
distinct-target `CorrectedPreabelianTransferData` constructor.

**Direct consumer advanced.** `ModularCurveLiteralSemantics` now contains
`correctedPreabelianTransferData`, fixing the distinct target group, datum,
maps, closed derived immersion, and target-to-base central isogeny internally.
The constructor consumes
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny` through the
proved equality of the target-ordered map with the standard map. Its explicit
remaining inputs are exactly the still-open product-reductivity, target
integral-model/two-level, and R1D/GST canonical-model package; it does not wrap
the consumed central-isogeny conclusion as a caller premise.

**A/B/C classification and metrics.** Rule **B**, SGA 3 Exposé XXII,
Proposition 4.2.10 and Remark 4.2.11(a), already recorded in the source ledger.
No new source boundary is introduced. The modular caller dependency is
advanced but not yet recorded as retired until the importing constructor
elaborates against the refreshed carrier. `B_SRC` is unchanged,
transfer-cone `B_ORACLE` remains zero, and `B_TOY` remains zero.

**Check and exact build boundary.** The scratch-import and direct focused
source checks both exposed the stale `CorrectedPreabelianTransferData.olean`,
which still presents the four former caller fields rather than the current
source carrier. Exactly one `.codex-runs/FOCUSED_BUILD_REQUEST` is recorded for
`RequestProject.Conditional.CorrectedPreabelianTransferSourceData`; no broad
build, audit-root build, global report, R6/R7 regression, or retired semantic
harness ran.

**Attempts.** One constructor representation was used. The stale-artifact
failure is retained as the build prerequisite rather than counted as a second
mathematical approach. M1 remains open and no completion marker is created.

---

## Invocation checkpoint — modular `SL₂ → PGL₂` direct consumer passed (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's remaining generic semantic migration
is broad; R1C's represented quotient, centre/kernel, adjoint datum, reflex
field, integral quotient, and derived central isogeny already have constructed
or narrow actual-object suppliers; R1D still requires the larger honest
moduli/reciprocity and canonical-model cone. R1E had the best immediate
retirement ratio because the refreshed preabelian carrier had one pending
direct modular consumer.

**Named dependency retired.** The focused check of
`ModularCurveLiteralSemantics.correctedPreabelianTransferData` now passes
against the refreshed `CorrectedPreabelianTransferData` carrier. The modular
constructor fixes the actual distinct target, actual derived embedding, and
actual target-to-base composite internally. It consumes only the exact
actual-object source theorem
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny` and derives the
target-ordered image-level central isogeny by the already proved represented
transport theorem. Thus
`caller_cover_derived_to_base_central_isogeny` is retired from the modular
public transfer path and strictly replaced by the semantically prior Rule-B
source theorem for the standard `SL₂ → PGL₂` morphism.

**Lean integration repair.** The refreshed carrier exposed one unrelated
definitional-reduction failure in the toric reflex-field inclusion. Rewriting
the actual modular reflex field with `reflexField_eq_rat` before reducing the
toric field proves the inclusion without adding a premise or source boundary.

**A/B/C classification and metrics.** Rule **B**, SGA 3 Exposé XXII,
Proposition 4.2.10 and Remark 4.2.11(a), already recorded below the actual
standard morphism. `B_SRC` is unchanged from the preceding checkpoint;
transfer-cone `B_ORACLE` remains zero and `B_TOY` remains zero. Public-path
caller freedom strictly decreases by the retired conclusion-shaped
central-isogeny premise. Product reductivity, target integral data, R1D, and
the honest model package remain open, so R1E and M1 are not complete.

**Checks passed.** Direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` against
the refreshed carrier. No broad build, audit-root build, global report, R6/R7
regression, or retired semantic harness ran.

**Attempts.** One proof representation was used for the reflex-field
elaboration repair. The named consumer is unblocked, so this cycle stops
rather than extending the same branch. No M1 completion marker is created.

---

## Invocation checkpoint — modular base prime constructed internally (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, while its remaining generic migration
is broad. R1C's represented quotient, centre/kernel, adjoint datum, reflex
field, integral quotient, and derived central isogeny are constructed or
narrow actual-object source inputs. R1D remains the larger honest
moduli/reciprocity and canonical-model cone. R1E had the best immediate
retirement ratio because the modular preabelian constructor still let callers
choose the base reflex prime even though its actual reflex field is proved to
be `ℚ` and the rational prime `p` is already fixed by the integral data.

**Named dependency retired.** `ratReflexRingEquiv` identifies the integers of
the actual bottom reflex field with `ℤ`, and `basePrime p hp` pulls the prime
ideal `(p)` back across that equivalence before transporting it along the
proved modular reflex-field equality. The modular
`correctedPreabelianTransferData` constructor no longer accepts a `basePrime`
argument: its base model, tower, cover model, generic map, ICM predicates, and
the final transfer carrier are all indexed by the internally constructed
prime. Thus `caller_modular_base_prime` is eliminated from the modular public
transfer path.

**A/B/C classification and metrics.** Rule **C**, internal number-field and
ideal mathematics. No B_SRC theorem, product-reductivity assertion, target
integral model, canonical-model assertion, normalization, pro-étale theorem,
or transfer conclusion was introduced. Public-path semantic caller choice
strictly decreases by one actual arithmetic object; `B_SRC` is unchanged,
transfer-cone `B_ORACLE` remains zero, and `B_TOY` remains zero. Product
reductivity, target integral data, R1D, and the honest model package remain
open, so R1E and M1 are not complete.

**Checks passed.** `/private/tmp/ModularBasePrimeProbe.lean`, direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, the
removed-argument signature search, and `git diff --check`. No focused build,
broad build, audit-root build, global report, R6/R7 regression, or retired
semantic harness ran.

**Attempts.** One mathematical representation was used. The first probe
failure was only a theorem-application syntax correction for prime-ideal
comap, not a distinct representation. The named consumer is unblocked, so the
cycle stops rather than extending this branch. No M1 completion marker is
created.

---

## Invocation checkpoint — modular target integral model and levels constructed (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison and rescan.** R1B's literal modular
SV1/SV2/SV3 bridge already feeds the public actual carrier, while its remaining
generic migration is broad. R1C's represented quotient, centre/kernel, adjoint
datum, reflex field, integral quotient, and derived central isogeny are already
constructed or narrow actual-object source inputs. R1D was inspected first:
Deligne's canonical-model existence theorem for the type-`A₁` datum is exact,
but the present `ModelGeometryBoundary` does not encode Deligne reciprocity or
canonicality, so merely choosing a boundary from a nonempty source statement
would preserve arbitrary-scheme semantic freedom and was rejected. The
independent R1E edge had the best immediate retirement ratio: construct the
fixed target integral model and its level maps while leaving the stopped
product-reductivity theorem explicit.

**Named dependency retired.** `standardTargetIntegralGroup` is the actual
represented product of the standard `GL₂/ℤ_(p)` model with `Gₘ/ℤ_(p)`.
`standardTargetGenericFibreEquiv` combines the existing tensor-product,
general-linear, and Laurent-coordinate base-change equivalences, and
`standardTargetIntegralModel` packages this fixed model from only its exact
remaining reductivity proof. The actual integral first projection and its
composite with the standard integral `GL₂ → PGL₂` quotient have proved
generic-fibre squares. `IntegralModelAtP.map_hyperspecialLevel_le` therefore
derives both target-to-cover and target-to-adjoint level containments.

The modular `correctedPreabelianTransferData` constructor no longer accepts a
caller-selected `targetIntegralModel`, `levelCompatibility`, or
`targetToCover_levelCompatibility`. Thus
`caller_modular_target_integral_model_and_levels` is eliminated from the
modular public transfer path and replaced by the strictly smaller mathematical
input that the fixed represented integral product is reductive.

**A/B/C classification and metrics.** Rule **C**, internal represented Hopf
algebra, tensor-product base change, and integral-point functoriality. Va3 §2.4
and Lemma 6.2.3 require the two actual hyperspecial containments, but no new
B_SRC theorem is introduced. Public-path `B_SEM` strictly decreases by removal
of one caller-selected integral group scheme and two caller-selected semantic
propositions; `B_SRC` is unchanged, transfer-cone `B_ORACLE` remains zero, and
`B_TOY` remains zero. The rational and integral product-reductivity proofs,
R1D, the base/cover canonical-model package, and the honest M1 witness remain
open. R1E and M1 are not complete.

**Nondegeneracy and checks.** The existing
`ModularCurveToricTarget.exists_distinct_points_same_cover_image` remains the
separating witness that the target is not the cover in disguise.
`/private/tmp/TargetIntegralModelProbe.lean`, direct focused
`lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, the
removed-argument signature search, and `git diff --check` pass. No focused
build, broad build, audit-root build, global report, R6/R7 regression, or
retired semantic harness ran.

**Attempts.** One mathematical representation was used: the coordinate
algebra of the product and its two integral projections. The intermediate
failures only refined the generator-level elaboration of the same
base-change square. The named consumer is unblocked, so this cycle stops
rather than retrying the separately stopped product-reductivity theorem. No
M1 completion marker is created.

---

## Invocation checkpoint — project rescan and highest-leverage R1D edge (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Project-level rescan.** The public modular path now constructs the literal
type-`A₁` Shimura semantics, represented adjoint quotient, reflex field, good
lattice and good embedding, good Hodge cover, distinct toric target, target
derived image and central-isogeny supplier, base prime, fixed target integral
group, and both target level containments. The exact remaining public modular
constructor inputs are two product-reductivity proofs and the base/cover
canonical-model package: `baseModel`, `baseModel_isICM`, `baseTower`,
`coverModel`, `coverGenericToBaseModel`, `coverNormalization`,
`coverNormalization_over`, `coverNormalization_isNormalization`,
`coverModel_proEtale`, and `coverModel_isICM`.

**Highest-leverage edge.** R1D canonical Shimura geometry is the dominant
dependency. Its first exact prerequisite is a non-vacuous, level-indexed
predicate `IsCanonicalShimuraModel D K M` for the actual modular data, whose
content includes the canonical descent/reciprocity characterization rather
than merely existence of an arbitrary scheme over the reflex field. From the
precise classical existence/uniqueness theorem, the adapter must construct
`canonicalShimuraModel D K` and hence
`ModelGeometryBoundary.genericShimuraVariety` internally. This one edge blocks
the entire base/cover model cone and mandatory witness clause V6. By contrast,
the rational and integral product-reductivity lemmas remove only the two
remaining target-group premises and do not unblock V6 or the normalization
package; that route also already reached the three-representation stop rule.

**Failed approach worth retaining.** Do not instantiate
`ModelGeometryBoundary.genericShimuraVariety` by choosing from a bare
nonemptiness theorem. The current `GenericShimuraVariety` carrier records only
a scheme, structure map, and healthy test class, so such a choice would retain
arbitrary-scheme semantic freedom and would be a conclusion-shaped oracle.
Likewise, do not cite Deligne existence before the canonicality/reciprocity
predicate has mathematical content.

**Exact next mathematical action.** Inspect the existing Hecke-action and
Shimura-component carriers and prototype, in a small scratch module, the
minimal source-faithful canonical descent/reciprocity data needed to define
`IsCanonicalShimuraModel` for the actual modular datum and level. Prove
isomorphism invariance and uniqueness of that predicate before adding the
narrow actual-object Deligne existence theorem and constructing the canonical
model noncomputably. Only then migrate the modular actual-to-transfer adapter.

**Checks.** This was an identification rescan only. No production source
check, focused build, broad build, audit, gate, or global report was run. No
Target-M completion marker is created.

---

## Invocation checkpoint — actual modular `X` and complex double quotient constructed (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Target claim and source mathematics.** R1D requires a mathematically defined
`IsCanonicalShimuraModel D K M`, and Deligne's canonical model is attached to
the complex Shimura variety
`G(ℚ) \ (X × G(𝔸_f)) / K`, where `X` is the `G(ℝ)`-conjugacy class of the
Hodge morphism. Vasiu's source records this complex-point description at
Va3 §2.5, citing Deligne `[De2, 2.1.1]`. The previous boundary token did not
contain either `X` or this quotient, so canonicity could not yet be stated
without arbitrary semantic choice.

**Mathematical progress.** New focused module
`RequestProject.Vasiu.ModularCurveConjugacyClass` constructs the actual
modular Hodge domain as the `GL₂(ℝ)`-conjugacy orbit of the represented complex
structure `hImaginaryMatrix`. It proves that the constructed Hodge point lies
in the orbit, that the orbit is conjugation-stable and pretransitive, and that
the identity matrix is not in it.

New focused module `RequestProject.Vasiu.ModularCurveComplexUniformization`
uses Mathlib's actual finite adele ring of `ℚ`, the represented point groups
`GL₂(ℚ)` and `GL₂(𝔸_f)`, and the actual diagonal homomorphisms to define the
relation

`(x,a) ~ (q x q⁻¹, q a k)`.

Reflexivity, symmetry, and transitivity are proved, yielding the actual type
`ComplexShimuraPoints K = GL₂(ℚ) \ (X × GL₂(𝔸_f)) / K`; its nonemptiness is
proved from the constructed Hodge point and identity finite adele. The public
modular literal-semantics module now imports this actual uniformization
carrier. This is Rule C internal mathematics; no B_SRC, B_ORACLE, B_TOY,
arbitrary scheme, canonical-model assertion, or transfer conclusion was
introduced.

**Failed approaches worth retaining.** Defining `X` directly as an orbit of
represented group morphisms would first require a general inner-automorphism
API for affine-group Hopf morphisms. For the fixed modular witness, the
faithful rank-two realization already determines the Hodge complex structure,
so the concrete `GL₂(ℝ)` matrix orbit is the shorter exact representation.
Do not replace the next reciprocity step by a bare equivalence with an
arbitrary scheme's point set: complex uniformization alone does not
characterize the canonical descent model.

**Checks passed.** PROBE PASSES:
`/private/tmp/ModularConjugacyProbe.lean` and
`/private/tmp/ModularShimuraComplexPointsProbe.lean`. PRODUCTION SOURCE CHECK
PASSES for both new focused modules. MODULE BUILD / `.olean` REFRESH PASSES
for both new focused modules. DOWNSTREAM SOURCE REGRESSION PASSES for
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`. No broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Exact current theorem/frontier.** R1D now has the actual analytic-set
carrier needed on the modular path. The next missing mathematical statement
is the canonical descent condition: construct the complex-point realization
of a scheme over the modular reflex field `ℚ`, identify it equivariantly with
`ComplexShimuraPoints K`, and state Deligne reciprocity on the special-point
subcarrier. Prove invariance under scheme isomorphism and uniqueness before
accepting the precise Deligne existence theorem as the narrow actual-object
B_SRC input and defining `canonicalShimuraModel` noncomputably. Product
reductivity, integral model existence, and the base/cover normalization cone
remain open. M1 and general Target M are not complete, so no completion marker
is created.

---

## Invocation checkpoint — rational complex points and Galois descent action constructed (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Target claim and exact source clause.** Va3 §2.8 characterizes the canonical
model over the reflex field by a `G(𝔸_f)`-equivariant complex realization and,
for every special pair `(T,{h})`, the reciprocity formula
`τ[h,a] = [h,a r(τ)]`.  The preceding checkpoint supplied the analytic double
quotient, so the closest missing prerequisite was the actual scheme-side
complex-point carrier over the modular reflex field `ℚ` and its Galois action.

**Mathematical progress.** New focused module
`RequestProject.Vasiu.CanonicalShimuraModelComplexPoints` defines complex
points of a scheme as morphisms `Spec ℂ ⟶ X`, proves their genuine left action
by `Aut_ℚ(ℂ)` via precomposition, and proves functoriality and equivariance.
It then restricts to complex points of a scheme over `Spec ℚ`, proves that the
Galois action preserves the structure triangle, and constructs the induced
action.  Scheme isomorphisms compatible with the rational structure induce
equivariant equivalences of rational complex points.  Finally,
`ComplexUniformization K X` is the exact equivalence between the constructed
double quotient and these rational complex points, with transport along
compatible scheme isomorphisms.  This is Rule C mathematics; it introduces no
canonicality assertion, source theorem, oracle, or toy witness.

**Failed approaches worth retaining.** Precomposition by `Spec(σ⁻¹)` does not
define the desired left action under Mathlib's multiplication convention for
`AlgEquiv`; it gives the opposite/right orientation.  Precomposition by
`Spec(σ)` is the genuine left action.  The eventual Artin reciprocity map must
therefore have its inverse/convention stated explicitly rather than hiding an
orientation error in the Galois action.  Also, all scheme complex points were
too weak: the carrier must be cut down to maps over `Spec ℚ`, and preservation
uses `σ.commutes q`.

**Checks passed.** PROBE PASSES:
`/private/tmp/SchemeComplexPointsProbe.lean`.  PRODUCTION SOURCE CHECK PASSES
for `RequestProject/Vasiu/CanonicalShimuraModelComplexPoints.lean`.  MODULE
BUILD / `.olean` REFRESH PASSES for the same focused module.  DOWNSTREAM SOURCE
REGRESSION PASSES for
`RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`.  No broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Exact current theorem/frontier.** The next missing object is the special-point
subcarrier of the modular double quotient.  For the fixed `GL₂` witness, define
the concrete CM criterion that a Hodge complex structure commutes with a
noncentral rational `GL₂` element, prove it invariant under rational
conjugation, descend it through the quotient relation, and construct the
standard CM point.  Then formulate the Artin reciprocity equation on that
subcarrier, prove `IsCanonicalShimuraModel` invariant under rational scheme
isomorphism and prove uniqueness before adding the narrow actual-object
Deligne existence theorem as B_SRC.  Product reductivity, integral model
existence, and the base/cover normalization cone remain open.  M1 and general
Target M are not complete, so no completion marker is created.

---

## Invocation checkpoint — modular special points descended to the double quotient (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Unresolved statement attacked.** The closest missing prerequisite for the
Va3 §2.8 canonical-model reciprocity equation was a mathematical special-point
subcarrier of `GL₂(ℚ) \ (X × GL₂(𝔸_f)) / K`.  Without that subcarrier the
formula `τ[h,a] = [h,a r(τ)]` could only be stated for every point or hidden in
an arbitrary predicate, neither of which is source-faithful.

**Mathematical progress.** New focused module
`RequestProject.Vasiu.ModularCurveSpecialPoints` constructs the rational
matrix `[[0,-1],[1,0]]` as an actual represented `GL₂(ℚ)` point and proves
that its diagonal image in `GL₂(ℝ)` is the previously constructed Hodge matrix
`hImaginaryMatrix`.  It defines a modular Hodge point to be special exactly
when its represented complex structure is defined over `ℚ`; for the modular
datum this is the concrete CM condition.  It proves specialness invariant
under rational conjugation, invariant in both directions under
`ComplexUniformizationRel`, and therefore descends it to a predicate
`IsSpecialPoint K` on the actual double quotient.  The standard Hodge point
with identity finite adele is constructed and proved special.  The public
modular literal-semantics module imports this result.  No source theorem,
oracle, toy witness, canonical model, or transfer conclusion was introduced.

**Failed approaches worth retaining.** A criterion phrased only as existence
of an unspecified noncentral commuting rational matrix would require a second
proof that it exactly detects the modular CM locus and would carry redundant
centrality bookkeeping.  Rationality of the complex-structure matrix is the
direct fixed-`GL₂` formulation and is closed under the quotient's conjugation.
The represented base-change identity did not simplify by raw unfolding alone;
the successful proof first establishes the reusable theorem
`rationalToRealGL2_eq_map`, reducing the diagonal embedding to ordinary
entrywise scalar extension.  The reverse quotient-invariance proof must use
the separately proved symmetry of the relation, not recursive invocation of
the iff theorem (which Lean correctly rejects as nonterminating).

**Checks passed.** PROBE PASSES:
`/private/tmp/ModularSpecialPointsProbe.lean`.  PRODUCTION SOURCE CHECK PASSES
for `RequestProject/Vasiu/ModularCurveSpecialPoints.lean`.  MODULE BUILD /
`.olean` REFRESH PASSES for that focused module.  DOWNSTREAM SOURCE REGRESSION
PASSES for `RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`.  No broad
build, audit-root build, global report, R6/R7 regression, or retired semantic
harness ran.

**Exact current theorem/frontier.** R1D now has the analytic double quotient,
rational-scheme complex points with their genuine `Aut_ℚ(ℂ)` action, complex
uniformization data, and a nonempty descended modular special-point locus.
The next missing mathematical statement is the explicit Artin-reciprocity
action on the finite-adelic coordinate of a special representative, with its
orientation matched to the proved left Galois action and with independence of
double-quotient representatives proved.  Package that equation with
`ComplexUniformization` as `IsCanonicalShimuraModel`, prove transport under
rational scheme isomorphism and uniqueness, and only then add the narrow
actual-object Deligne existence theorem as B_SRC and define the modular
canonical model noncomputably.  Product reductivity, integral model existence,
and the base/cover normalization cone remain open.  M1 and general Target M are
not complete, so no completion marker is created.

---

## Invocation checkpoint — full modular Shimura tower action (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, and its remaining generic migration
is broad. R1C's represented quotient, kernel/centre, adjoint datum, reflex
field, integral quotient, and standard derived central isogeny are constructed
or narrow actual-object source inputs. R1E's remaining product-reductivity
route is stopped after three materially different representations. R1D has
the best dependency-retirement ratio because its canonical model geometry
blocks both base/cover model carriers and mandatory witness clause V6.

**Semantic correction and mathematical progress.** Va3 §2.8 states the
reciprocity rule on the full Shimura tower carrying the `G(𝐸_f)`-action. An
arbitrary fixed right-`K` quotient does not admit right translation by an
element outside the normalizer of `K`, so imposing the Artin action directly
on the existing fixed-level quotient would not be representative-independent.
`FullComplexUniformizationRel` now constructs the rational-left quotient
before finite level. Its equivalence-relation laws are proved,
`ComplexShimuraTowerPoints` is the resulting actual carrier,
`towerRightTranslate` is proved well-defined with its identity and
multiplication laws, and `towerToLevel` gives the canonical map to every
existing fixed-level double quotient.

**Direct consumer and A/B/C classification.** The next R1D special-point
reciprocity predicate can now use the actual full-tower action and then feed
the canonical-model geometry required by
`ModularCurveLiteralSemantics.correctedPreabelianTransferData`. This is Rule
**C**, internal quotient and group-action mathematics. No Artin map, B_SRC
input, canonical-model assertion, arbitrary scheme, oracle, integral model,
or transfer conclusion was introduced. Public-path `B_SEM`, `B_SRC`,
transfer-cone `B_ORACLE`, and `B_TOY` are unchanged. The named dependency
`caller_modular_canonical_model_geometry` is advanced but not retired.

**Checks and exact build boundary.**
`/private/tmp/ModularFullTowerProbe.lean` and direct focused
`lake env lean RequestProject/Vasiu/ModularCurveComplexUniformization.lean`
pass. The next importing special-point probe needs a fresh focused `.olean`
for `RequestProject.Vasiu.ModularCurveComplexUniformization`; exactly one
`.codex-runs/FOCUSED_BUILD_REQUEST` is recorded and the cycle stops. No broad
build, audit-root build, global report, R6/R7 regression, or retired semantic
harness ran.

**Attempts.** One mathematical representation was used. Two failed production
checks only exposed definitional reduction inside the same quotient-map proof
and were repaired without changing the representation. Product reductivity,
the Artin reciprocity source input, `IsCanonicalShimuraModel`, canonical-model
existence/uniqueness, integral model existence, and the base/cover
normalization package remain open. M1 is not claimed and no completion marker
is created.

---

## Invocation checkpoint — source-faithful modular CM locus (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's concrete SV1/SV2/SV3 predicates are
already consumed by the modular public semantic carrier, while a generic
migration has no closer modular constructor argument. R1C's quotient,
kernel/centre, adjoint datum, reflex field, prime, and central-isogeny inputs
are constructed or narrow source inputs. The R1E/M1 constructor inventory is
two stopped product-reductivity proofs plus nine base/cover model inputs; all
nine geometry inputs depend on R1D. R1D therefore remains the best retirement
edge for `caller_modular_canonical_model_geometry`, directly upstream of
`correctedPreabelianTransferData`.

**Source correction and mathematical progress.** Va3 §2.4.2 defines special
points through torus special pairs, so rationality of the Hodge complex-
structure matrix was too narrow: it retained essentially the fixed
`ℚ(i)` presentation rather than the full modular CM locus.
`IsSpecialHodgePoint` now requires an actual noncentral rational `GL₂` point
commuting with the Hodge complex structure. The standard imaginary matrix is
proved noncentral, and rational conjugation is proved to preserve both
commutation and noncentrality. The corrected predicate descends to the
fixed-level double quotient and, newly, to the full Shimura tower as
`IsSpecialTowerPoint`; the standard tower point is special and projection to
every level preserves specialness. This supplies the actual special-point
carrier on which Va3 §2.8 states reciprocity.

**A/B/C classification and metrics.** Rule **C**, internal matrix and group
mathematics. No B_SRC input, canonical-model assertion, arbitrary scheme,
oracle, integral model, or transfer conclusion was added. `B_SEM`, `B_SRC`,
transfer-cone `B_ORACLE`, and `B_TOY` are unchanged. The named dependency is
advanced but not retired.

**NEWLY DISCOVERED source dependency.** The next semantically prior theorem is
that the rational centralizer generated by the noncentral commuting
endomorphism is the represented quadratic CM torus of the special pair. This
is Rule C mathematics and must precede the narrow Va3 §2.7 Artin-reciprocity
`B_SRC` input. Independently, the production `ModelGeometryBoundary` is
indexed by a subgroup of rational points, whereas Va3's canonical variety is
indexed by finite-adelic level (hyperspecial at `p` plus away-from-`p` level).
The actual-to-transfer adapter must resolve that exact level mismatch rather
than choose a generic scheme. These are tied to the existing generic-variety
fields consumed by `CorrectedPreabelianTransferData`; they are not new
administrative milestones.

**Checks.** `/private/tmp/ModularCMSpecialProbe.lean` passes. Direct focused
checking and the focused named build of
`RequestProject.Vasiu.ModularCurveSpecialPoints` pass. The downstream focused
source check of `RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` and
`git diff --check` pass. No broad build, audit-root build, global report,
R6/R7 regression, or retired semantic harness ran.

**Attempts and next action.** One mathematical representation was used: a
noncentral rational centralizer point. Lean elaboration required only local
coercion and conjugation-cancellation repairs. Next construct the actual
quadratic centralizer algebra/torus and its embedding into represented
`GL₂`; then state Va3 §2.7 as the smallest actual-object-indexed `B_SRC`
reciprocity theorem. Product reductivity, canonical-model existence and
uniqueness, integral models, and the normalization package remain open. M1 is
not claimed and no completion marker is created.

---

## Invocation checkpoint — represented standard CM subgroup (2026-08-27, newest authoritative)

**Frontier rescan.** R1B remains already consumed on the concrete modular
path; R1C remains constructed or narrowed to actual-object source inputs;
R1E's product reductivity is still stopped after three representations, while
all nine model inputs continue to share R1D. The R1D special-pair edge remains
the smallest prerequisite for `caller_modular_canonical_model_geometry` and
its direct `correctedPreabelianTransferData` consumer.

**Mathematical progress.** New focused module
`RequestProject.Vasiu.ComplexMultiplicationTorus` proves over every
commutative base that the matrix-shape equations `x₀₀=x₁₁` and
`x₀₁=-x₁₀` generate a Hopf ideal in represented `GL₂`, constructs
the resulting actual closed subgroup, and proves its algebra-valued point
criterion. On the rational specialization,
`rationalImaginaryPoint_mem_standardCMTorus` and
`exists_standardCMTorusImaginaryPoint` show that the standard rational
multiplication-by-`i` matrix lifts to an actual point of this represented
subgroup. This is the group object underlying the standard CM special-pair
candidate, not a caller-chosen torus.

**Honesty and classification.** The subgroup has not yet been formally
identified after real base change with the constructed Deligne torus, so this
checkpoint does not claim a completed `Res_{ℚ(i)/ℚ} Gₘ` identification or
special-pair factorization. That exact base-change equivalence and
factorization of the modular Hodge morphism is the next Rule C theorem. Only
after it exists can Va3 §2.7 be introduced as a narrow actual-object-indexed
Artin-reciprocity `B_SRC` input. `B_SEM`, `B_SRC`, transfer-cone `B_ORACLE`,
and `B_TOY` are unchanged; the named dependency is advanced, not retired.

**Checks.** `/private/tmp/ComplexMultiplicationTorusProbe.lean`, direct
focused checks of `ComplexMultiplicationTorus.lean` and
`ModularCurveSpecialPoints.lean`, focused named builds of both modules,
the downstream focused source check of `ModularCurveLiteralSemantics.lean`,
and `git diff --check` pass. No broad build, audit-root build, global report,
R6/R7 regression, or retired semantic harness ran.

**Attempts and next action.** A single generic matrix-shape Hopf-ideal
representation succeeded. Next transport this closed subgroup through the
existing general-linear coordinate base-change equivalence, identify its
real quotient with `DeligneTorus.affineGroup`, and factor the modular Hodge
morphism through it. Product reductivity, canonical-model existence and
uniqueness, integral models, and normalization remain open. M1 is not claimed
and no completion marker is created.

---

## Invocation checkpoint — standard modular CM special-pair factorization (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** R1B's literal modular SV1/SV2/SV3 bridge
already feeds the public actual carrier, and its remaining generic migration
has no closer modular consumer. R1C's quotient, kernel/centre, adjoint datum,
reflex field, prime, integral quotient, and standard central isogeny are
constructed or narrow actual-object source inputs. R1E's fixed product
reductivity route remains stopped after three representations, while its nine
base/cover geometry inputs all share R1D. R1D therefore retained the best
dependency ratio for `caller_modular_canonical_model_geometry`, directly
upstream of `correctedPreabelianTransferData`.

**Mathematical progress.** New focused module
`RequestProject.Vasiu.ModularCurveCMSpecialPair` base-changes the actual
rational matrix-shape CM closed subgroup. The existing represented `GL₂`
coordinate base-change equivalence is proved to carry the extended defining
Hopf ideal exactly to the real matrix-shape ideal, so the transported closed
subgroup is the direct real CM subgroup. Its quotient coordinate algebra is
then identified with `DeligneTorus.affineGroup.Coord`. The actual modular
Hodge morphism is factored through that quotient, the factorization square is
proved, and the factor is proved to be a represented-group isomorphism by the
explicit coordinate equivalence. The rational inclusion is also proved to be
an actual closed immersion. This supplies the concrete standard special pair
required before the Va3 §2.7 reciprocity input.

**A/B/C classification and metrics.** Rule **C**, internal represented
Hopf-algebra and scalar-extension mathematics. No reciprocity theorem,
canonical-model assertion, scheme, integral model, B_SRC input, oracle, toy
witness, or transfer conclusion was added. Public-path `B_SEM`, `B_SRC`,
transfer-cone `B_ORACLE`, and `B_TOY` are unchanged. The named dependency
`caller_modular_canonical_model_geometry` is advanced, not retired.

**Checks and exact build boundary.** `/private/tmp/CMSpecialPairProbe.lean`,
direct focused
`lake env lean RequestProject/Vasiu/ModularCurveCMSpecialPair.lean`, and
`git diff --check` pass. `ModularCurveSpecialPoints` now imports the focused
special-pair module; checking that consumer requires a fresh
`RequestProject.Vasiu.ModularCurveCMSpecialPair.olean`, so exactly one focused
build request is recorded and the cycle stops. No broad build, audit-root
build, global report, R6/R7 regression, or retired semantic harness ran.

**Attempts and next action.** One mathematical representation succeeded:
transport the actual base-changed Hopf ideal and compare quotient coordinates.
The next semantically prior statement is the smallest actual-object-indexed
Va3 §2.7 Artin-reciprocity `B_SRC` theorem on this constructed special pair,
with its orientation matched to the proved left `Aut_ℚ(ℂ)` action and the
full-tower right action. Then define the canonical reciprocity predicate and
consume Deligne existence. Product reductivity, integral models,
normalization/pro-étale geometry, and M1 remain open; no completion marker is
created.

---

## Invocation checkpoint — standard modular CM reciprocity quotient (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory frontier comparison.** The modular R1B literal predicates already
feed the actual carrier, while its remaining generic migration is broad. R1C's
represented quotient, kernel/centre, adjoint datum, reflex field, integral
quotient, and standard central isogeny are constructed or narrow source
inputs. The independent R1E product-reductivity route remains stopped after
three proof representations, and its nine model inputs share the R1D geometry
blocker. R1D therefore retained the best dependency ratio for
`caller_modular_canonical_model_geometry`, directly upstream of
`correctedPreabelianTransferData`.

**Mathematical progress and source correction.** New focused module
`RequestProject.Vasiu.ModularCurveCMReciprocity` preserves the literal target
of Va3 §2.7 rather than replacing it by a chosen finite-adelic element. It
constructs the actual finite-adelic matrix subgroup of the represented
standard CM torus, proves it commutative from its two matrix-shape equations,
constructs the diagonal rational-point subgroup, and forms
`T(𝔸_f)/closure(T(ℚ))`. The actual subgroup of `Aut_ℚ(ℂ)` fixing `i` supplies
the source carrier. `Va3Section27StandardCMReciprocity` is the narrow
actual-object-indexed global-Artin input, and a representative is selected
internally only after its quotient class is fixed. The later
`SatisfiesStandardCMReciprocity` predicate states the standard special-point
Galois equation separately from the source theorem.

**A/B/C classification and metrics.** The quotient and commutativity theorem
are Rule **C** internal mathematics. The reciprocity homomorphism is Rule
**B**, Va3 §2.7 lines 941--965, with global class field theory and the stated
geometric-Frobenius convention. `B_SRC` gains this exact standard-pair input;
public-path `B_SEM`, transfer-cone `B_ORACLE`, and `B_TOY` are unchanged. The
named dependency is advanced, not retired, because Va3 §2.8 requires every
special pair and the production finite-adelic-level adapter remains open.

**Exact build boundary.** The new module's source check genuinely requires a
fresh focused `.olean` for
`RequestProject.Vasiu.ModularCurveSpecialPoints`, whose direct source check
already passes against the refreshed CM-special-pair dependency. Exactly one
focused build request is recorded and the cycle stops. No broad build,
audit-root build, global report, R6/R7 regression, or retired semantic harness
ran.

**Attempts and next action.** One representation succeeded: realize the torus
inside topological matrix `GL₂`, prove commutativity entrywise, and quotient by
the actual closure of rational points. After the focused build, check the new
module, then generalize the standard-pair reciprocity law to the actual
special-pair carrier required by Va3 §2.8 and consume it in the non-vacuous
`IsCanonicalShimuraModel` predicate. Product reductivity, integral models,
normalization/pro-etale geometry, and M1 remain open; no completion marker is
created.

---

## Invocation checkpoint — forced rescan and reciprocity transport (2026-08-27, newest authoritative)

**Authoritative roadmap revision:** Revision 3.2.

**Mandatory project-level rescan.** R1B's literal modular SV1/SV2/SV3
predicates already feed `actualAdjointDatum` and the public residual carrier;
its remaining generic migration retires no closer modular constructor input.
R1C's represented quotient, centre/kernel, adjoint datum, reflex field,
integral quotient, and derived central isogeny are constructed or narrow
actual-object source inputs. The independent R1E product-reductivity edge
would remove two explicit inputs, but it remains stopped after the three
recorded representations reached the same custom split-root-generation
obstruction and it has no exact source theorem. R1D remains the only viable
edge shared by the nine base/cover geometry inputs and M1 witness clause V6.

**Mathematical and Lean result.** The pending focused source check of
`RequestProject.Vasiu.ModularCurveCMReciprocity` now passes. The actual subgroup
of `Aut_ℚ(ℂ)` fixing `i` is closed under inverses, the internally selected
representative is used through its proved quotient class, and
`SatisfiesStandardCMReciprocity.of_iso` proves that the standard-CM Galois
equation is invariant under every isomorphism of rational schemes over
`Spec ℚ`. This is the exact transport lemma required before a canonical-model
predicate can be isomorphism invariant; it is not a claim that one standard
special pair characterizes the canonical model.

**A/B/C classification and metrics.** The transport theorem is Rule **C**
scheme/Galois mathematics over the already recorded Rule-B Va3 §2.7
standard-pair reciprocity input. Public-path `B_SEM`, `B_SRC`, transfer-cone
`B_ORACLE`, and `B_TOY` are unchanged. The named dependency
`caller_modular_canonical_model_geometry` is advanced, not retired.

**Exact obstruction and next action.** Va3 §2.8 quantifies over every special
pair on the full Shimura tower, whereas the production
`ModelGeometryBoundary.genericShimuraVariety` is finite-level and indexed by a
subgroup of rational points. The next smallest honest construction is an
actual all-special-pairs reciprocity carrier together with the full-tower to
finite-level descent law; only then may `IsCanonicalShimuraModel` and the
narrow Deligne existence/uniqueness B_SRC theorem be introduced. Do not replace
this mismatch by a bare nonemptiness theorem for an arbitrary scheme.

**Checks.** Focused
`lake env lean RequestProject/Vasiu/ModularCurveCMReciprocity.lean` and
`git diff --check` pass. No focused build, broad build, audit-root build,
global report, R6/R7 regression, or retired semantic harness ran. One
mathematical representation was used; the initial failures were local
elaboration repairs within that representation. Product reductivity, full
canonical-model existence/uniqueness, integral models, normalization/pro-etale
geometry, and M1 remain open. No completion marker is created.

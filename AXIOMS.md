# Scope of this historical axiom inventory

The dated reports below describe particular declarations and earlier verification
rounds. They are not a current whole-repository certificate or proof of the
remaining geometric hypotheses. A theorem parameter is an assumption even when
it does not appear in `#print axioms`.

Under the current [development policy](AGENTS.md), the global semantic gate and
report subsystem is retired. References below to a gate run or enforcement at
build time describe historical workflows; focused guard modules remain allowed
and must actually be checked before their results are reported as current.
The permitted foundational axiom set is `propext`, `Classical.choice`, and
`Quot.sound`; a declaration can use a subset. Printing an axiom list alone is
not a failing assertion against unexpected axioms. This documentation change
does not run or reinstate a global gate and does not certify a new Lean check.

See [CURRENT_FRONTIER.md](CURRENT_FRONTIER.md) for the published mathematical
scope. Historical reports and rollback notices are preserved below.

---

# `#print axioms` for the K-CERT round (2026-09-20)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.StandardModularPrimeToPCompactOpenLevels.primeToPGroup_isTopologicalGroup`
- `VasiuICM.StandardModularPrimeToPCompactOpenLevels.primeToPGroup_locallyCompact`
- `VasiuICM.StandardModularPrimeToPCompactOpenLevels.primeToPGroup_totallyDisconnected`
- `VasiuICM.StandardModularPrimeToPCompactOpenLevels.modularPrimeToPPrincipalLevel_antitone`
- `VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.carrier`
- `VasiuICM.StandardModularActualPrimeToPCarrier.actualModularPrimeToPICM`
- `VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.model_extensionProperty`
- `VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.finiteLevelGeometry`
- `VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.transition_fineLevel_not_isIso`
- `VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.baseTower_isNonconstant`
- `VasiuICM.StandardModularActualPrimeToPCarrier.levelThree_proj_not_isIso`
- `VasiuICM.StandardModularActualPrimeToPCarrier.actualModularAmbientPair`
- `VasiuICM.StandardModularActualPrimeToPCarrier.actual_full_isFullPrimeToPCanonicalModel`
- `VasiuICM.StandardModularActualPrimeToPCarrier.actualHonestM1Witness`
- `VasiuICM.StandardModularActualPrimeToPCarrier.targetMConclusion_ofActualModularSource`

---

# `#print axioms` for the wiring-bundle deletion / residual-clause round (2026-09-20)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.StandardModularActualProduction.productionBaseModel_surjective`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofPrimeToP`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofPrimeToP_baseModel_quasiCompact`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofPrimeToPFull_baseModel_quasiCompact`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isICM_of_genericIso_of_extensionProperty`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrectedResidual`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofPrimeToP`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofPrimeToPResidual`

---

# `#print axioms` for the full-object / finite-level separation round (2026-09-19, third)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.ICMGeometry.IsIntegralCanonicalModel.toFullPrimeToP`
- `VasiuICM.FullHeckeICM.FullPrimeToPICM.isFullPrimeToPCanonicalModel`
- `VasiuICM.FullHeckeICM.FullPrimeToPICM.finiteLevelGeometry`
- `VasiuICM.ICMGeometry.extendGenericActionOfHealthyRegular`
- `VasiuICM.ICMGeometry.extendGenericActionOfHealthyRegular_generic`
- `VasiuICM.ICMGeometry.extendGenericAction_eq_ofHealthyRegular`
- `VasiuICM.ModelGeometryBoundary.IsIntegralCanonicalModel.toFullPrimeToP`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isFullICM_of_genericIso`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isFullICM_and_not_isICM_of_action_nondiscrete`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isICM_iff_isFullICM_and_smooth`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.not_exists_productionInput_baseModel_eq_of_action_nondiscrete`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.coverModel_isFullICM_of_genericIso`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.not_coverModel_isICM_full_of_action_nondiscrete`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofFullObject`
- `VasiuICM.StandardModularHeckePrimeToPModel.ModularPrimeToPICM.finiteLevelGeometry`

---

# `#print axioms` for the `hproj` wiring / ambient quasi-compactness round (2026-09-19)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3WiringInputs_hproj`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedToAmbient`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_baseModelOverTargetPrime`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedComponent_of_baseModel`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_baseModelOverTargetPrime_of_descendedComponent`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_baseModel_of_baseModelOverTargetPrime`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedComponent_iff`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.quasiCompact_descendedComponent_iff_baseModel`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3WiringInputs.hqc`

# `#print axioms` for the Remark 3.2.15 / field `V` round (2026-09-17, third round)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.ICMGeometry.mem_range_genericFibreMap_of_mem_range`
- `VasiuICM.ICMGeometry.Remark3215.isIso_pieceLift`
- `VasiuICM.ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen`
- `VasiuICM.ICMGeometry.Remark3215.isClosedImmersion_of_generic_clopen`
- `VasiuICM.Va3EffectiveGaloisComponentDescent.va3Remark3215CompactLevelOpenClosed_of_icm`
- `VasiuICM.Va3EffectiveGaloisComponentDescent.va3CompactQuotientProFinite_of_comparison`
- `VasiuICM.Va3EffectiveGaloisComponentDescent.va3CompactQuotientExtensionPropertyDescent_of_comparison`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3VCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerCorrectedWithV`

# `#print axioms` for the Jacobian-criterion round (2026-09-15)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.Foundations.Derivation.mem_of_mem_sq`
- `VasiuICM.Foundations.jacobian_no_relation`
- `VasiuICM.Foundations.isRegularLocalRing_quotient_span_prefix_of_independent`
- `VasiuICM.Foundations.isRegularRing_mvPolynomial_of_finite`
- `VasiuICM.Foundations.isRegularRing_of_isStandardSmooth`
- `VasiuICM.Foundations.smoothFieldFiberRegularStalksInput`
- `VasiuICM.Foundations.isRegularRing_of_smooth_dvr'`
- `VasiuICM.ICMGeometry.isRegularLocalRing_stalk_of_smooth'`
- `VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_unconditional`
- `VasiuICM.Foundations.isRegularLocalRing_atPrime_of_smooth_over_domain_of_comap_eq_bot`
- `VasiuICM.Foundations.isRegularLocalRing_atPrime_of_smooth_over_regular`
- `VasiuICM.Foundations.isRegularRing_of_smooth_over_regular`

# `#print axioms` for the actual-boundary Va3 6.1.2 / 6.2.3 round (2026-09-13)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.StandardModularActualCoverNormalization.CoverModelPresentation.toBase_isNormalization`
- `VasiuICM.StandardModularActualCoverNormalization.CoverModelPresentation.exists_iso_coverNormalizationModel`
- `VasiuICM.StandardModularActualCoverNormalization.CoverModelPresentation.coverNormalizationMorphism_isVasiuProEtaleCover`
- `VasiuICM.StandardModularActualCoverNormalization.CoverModelPresentation.coverNormalizationModel_isICM`
- `VasiuICM.StandardModularActualCoverNormalization.actual_coverNormalizationMorphism_isVasiuProEtaleCover`
- `VasiuICM.StandardModularActualCoverNormalization.actual_coverNormalizationModel_isICM`
- `VasiuICM.StandardModularActualCoverNormalization.identityPresentation`
- `VasiuICM.StandardModularActualVa3Component.actualBoundaryPresentation`
- `VasiuICM.StandardModularActualVa3Component.actualModularBoundary_functoriality_hom_isIso`
- `VasiuICM.StandardModularActualVa3Component.toricToCover_functoriality_hom_isIso`
- `VasiuICM.StandardModularActualVa3Component.actual_va3ComponentComparison`
- `VasiuICM.StandardModularActualVa3Component.actual_sourceIntegralComponent`
- `VasiuICM.StandardModularActualVa3Component.actual_sourceIntegralComponent_faithfullyFlat`

# `#print axioms` for the level-three component tower round (2026-09-10)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.StandardModularIntegralLevelThree.zeta_cyclotomic`
- `VasiuICM.StandardModularIntegralLevelThree.cycMap_comp_algebraMap`
- `VasiuICM.StandardModularLevelThreeComponentTower.tower_isNonconstant`
- `VasiuICM.StandardModularLevelThreeComponentTower.tower_transition_finite`
- `VasiuICM.StandardModularLevelThreeComponentTower.tower_transition_surjective`
- `VasiuICM.M1Production.fixedModularBaseTower_isNonconstant`
- `VasiuICM.M1Production.fixedModularTransferData_baseTower_isNonconstant`

# `#print axioms` for the field-base integrality completion (M-CRYS 6R)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.SmoothReduced.isReduced_of_smooth`
- `VasiuICM.SmoothReduced.isReduced_of_smooth_over_field`
- `VasiuICM.FieldGlobalSections.isField_of_isIntegral_of_trivialIdempotents`
- `VasiuICM.FieldGlobalSections.nontrivial_globalSections`
- `VasiuICM.FieldGlobalSections.eq_zero_or_one_of_isIdempotentElem`
- `VasiuICM.FieldGlobalSections.isField_globalSections_of_universallyClosed`
- `VasiuICM.FieldGlobalSections.connectedSpace_of_connected_geometric_fibre`
- `VasiuICM.AbelianSchemeCore.isReduced_carrier`
- `VasiuICM.AbelianSchemeCore.connectedSpace_carrier`
- `VasiuICM.AbelianSchemeCore.isIso_appTop`
- `VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field`
- `VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field`
- `Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field`

The same check is enforced mechanically at build time by
`RequestProject/Audit/AbelianFieldIntegralityCompletionGuards.lean`.

# `#print axioms` for the tame finite étale invariants round

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.Verified.isSeparable_quotient_of_subalgebra_of_etale`
- `VasiuICM.Verified.etale_subalgebra_of_etale_over_field`
- `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field`
- `VasiuICM.Verified.reynolds`
- `VasiuICM.Verified.flat_fixedPoints_of_isUnit_card`
- `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card`
- `VasiuICM.Verified.baseChangeMap_injective`
- `VasiuICM.Verified.range_baseChangeMap_eq_fixed`
- `VasiuICM.Verified.baseChangeEquivFixedPoints`
- `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field`
- `VasiuICM.Verified.formallyUnramified_of_residueField_fibres`
- `VasiuICM.Verified.finitePresentation_fixedPoints_of_isUnit_card`
- `VasiuICM.Verified.etale_fixedPoints_of_tame`
- `VasiuICM.Verified.etale_fixedPoints_of_hom`
- `VasiuICM.Verified.tameFiniteEtaleInvariantPackage`
- `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree`

These are also checked mechanically at build time by
`RequestProject/Audit/TameInvariantEtaleGuards.lean` and
`RequestProject/Audit/TameFiniteEtaleInvariantFieldBaseGuards.lean`.

> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# `#print axioms` for the complete-local / localized-invariants round

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent`
- `VasiuICM.CompleteLocal.maximalIdeal_le_map_of_cotangent`
- `VasiuICM.CompleteLocal.exists_sub_mem_map_of_residue`
- `VasiuICM.CompleteLocal.exists_sub_mem_map_mul`
- `VasiuICM.CompleteLocal.surjective_of_approximation`
- `VasiuICM.completeLocalTangentSurjectivityPackage`
- `VasiuICM.Verified.isInvariant_localizedAdjacentAction`
- `VasiuICM.Verified.localizationTameInvariantPackage`
- `VasiuICM.Verified.localization_fixedSubalgebra_equiv_unconditional`
- `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_unconditional`

These are also checked mechanically at build time by
`RequestProject/Audit/CompleteLocalNakayamaGuards.lean` and
`RequestProject/Audit/LocalizedTameInvariantGuards.lean`.

# `#print axioms` for the pullback round (M-CRYS 6P)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.CommGroupSchemeOver.fibProd`
- `VasiuICM.CommGroupSchemeOver.fibProdLift`
- `VasiuICM.CommGroupSchemeOver.flat_fibProdFst`
- `Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong`
- `Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong_universal`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlong`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.diagonalSplitting`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlongProj_isSplit`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.contractedProductQuotient_pullbackAlongProj`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_pullbackAlongProj`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_comp`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_congr`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_descentDatum`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_id`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_id`
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_comp`
- `Va3.Dieudonne.Messing.vectorExtensionPushoutLF_pullbackAlongProj`

The same check is enforced mechanically at build time by
`RequestProject/Audit/VectorExtensionPullbackGuards.lean`.

# `#print axioms` for the field-base constancy round (M-CRYS 6M)

Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports exactly
`[propext, Classical.choice, Quot.sound]`:

- `AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField`
- `AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section`
- `VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed`
- `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed`
- `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed`
- `Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_over_field`
- `VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field`
- `Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field`
- `Va3.Dieudonne.Messing.structureSheafConstancy_of_universallyClosed`

The same check is enforced mechanically at build time by
`RequestProject/Audit/AbelianConstancyProperFieldBaseGuards.lean`.

# Minimal-core release axiom inventory (2026-07-31)

Built with Lean `v4.28.0` and Mathlib `v4.28.0`.  Each requested public result
reports exactly `[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.Conditional.sectioned_finite_twoGroup_completedCover_isEtale_actual`
- `VasiuICM.Conditional.gst_preabelian_finiteLevel_sourceDerived`
- `targetLie_le_degreeFourTensorStabilizer_of_perfectForms`
- `VasiuICM.truncatedExp_smul_mul_truncatedExp_smul`
- `VasiuICM.RootVectorNilpotenceData.rootOneParameter_add`
- `VasiuICM.RootVectorNilpotenceData.rootOneParameter_inverse`

The minimal dependency cone contains no `sorry`, `admit`, custom `axiom`,
`unsafe`, or `implemented_by`.  This axiom result does not remove caller-supplied
structures: notably, the finite-level theorem still takes
`Open.GSTCanonicalLiftReductionsDense`, canonical-Witt-lift geometry, generic
étaleness, and purity, while the tensor theorem takes
`EndLieTraceKillingData` with perfect trace/Killing data.

# `#print axioms` for the principal theorems (iteration 16)

All verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  Each reports exactly
`[propext, Classical.choice, Quot.sound]` unless noted:

- `VasiuICM.Conditional.existsUnique_proj_of_map_to_local`
- `VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition.existsUnique_factor_of_map_to_local`
- `VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition.factorIdempotent_isIdempotent`
- `VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition.factorIdempotent_orthogonal`
- `VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition.sum_factorIdempotent_eq_one`
- `VasiuICM.Conditional.HenselianFiniteAlgebraDecomposition.factorProjection_factorIdempotent_self`
- `VasiuICM.Conditional.completedBaseChange_moduleFinite`
- `VasiuICM.Conditional.IsLocalRing.isIdempotentElem_eq_zero_or_one` — `[propext, Quot.sound]`
- `VasiuICM.Conditional.completedBaseChangeSection_tmul` — `[propext, Quot.sound]`

Interfaces (no proofs, standard external content only):
`HenselianFiniteAlgebraDecomposition` (now requiring `[HenselianLocalRing R]`),
`HenselianFactorFunctoriality`, `GSTCompletedLocalBaseData`,
`StrictHenselianEtaleLocalTrivialityPackage`, `HeightOneLocalizationDVRPackage`.

---

# `#print axioms` for the principal theorems (iteration 15)

All new declarations below verified with Lean `v4.28.0` / Mathlib `v4.28.0`,
each reporting exactly `[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.Verified.isInvariant_localization`
- `VasiuICM.Verified.TwoGroupTower.adjacent_selectedLocal_isInvariant`
- `VasiuICM.Verified.TwoGroupTower.primeCompl_image_le_nonZeroDivisors`
- `VasiuICM.Verified.TwoGroupTower.adjacentBaseChange_moduleFinite`
- `VasiuICM.Verified.TwoGroupTower.adjacentBaseChangeSection_mk`
- `VasiuICM.Verified.diagonalRingEquiv_swapFixed` (+ `range_diagonalRingHom_eq_swapFixed`)

The `Conditional/StandardHenselianLocalAlgebra.lean` structures are interfaces
(no proofs), carrying only standard external local-algebra content.

# `#print axioms` for the principal theorems (iteration 14)

All new declarations below verified with Lean `v4.28.0` / Mathlib `v4.28.0`,
each reporting exactly `[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.Verified.TwoGroupTower.adjacentQuotientAlgAction` (+ `_toRingEquiv`, `_mk`)
- `VasiuICM.Verified.TwoGroupTower.stage_moduleFinite_over_zero`
- `VasiuICM.Verified.TwoGroupTower.adjacent_moduleFinite`
- `VasiuICM.Verified.isInvariant_fractionRing`
- `VasiuICM.Verified.isIntegrallyClosed_of_isInvariant`
- `VasiuICM.Verified.TwoGroupTower.adjacentFractionAction`
- `VasiuICM.Verified.TwoGroupTower.adjacent_fraction_isInvariant`
- `VasiuICM.Verified.TwoGroupTower.stage_isIntegrallyClosed`
- `VasiuICM.Verified.TwoGroupTower.adjacent_generic_trivial_or_quadratic`
- `VasiuICM.Verified.TwoGroupTower.stagePrime` (+ `stagePrime_isPrime`, `_comap_adjacent`, `_last`)
- `VasiuICM.Verified.TwoGroupTower.localizedAdjacentHom`
- `VasiuICM.Verified.TwoGroupTower.localizedStageSection` (+ `_comp`)
- `VasiuICM.Verified.TwoGroupTower.decompositionSubgroup` (+ `_card`)

# `#print axioms` for the principal theorems (iteration 12)

All new declarations verified with Lean `v4.28.0` / Mathlib `v4.28.0`, reporting
exactly `[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.Verified.exists_sqrtGenerator_of_orderTwo_aut`
- `VasiuICM.Verified.orderTwo_trivial_or_sqrtGenerator`
- `VasiuICM.Verified.algebraMap_surjective_of_orderTwo_trivial`
- `VasiuICM.Verified.QuadraticGenericFiberData.ofOrderTwoAut`
- `VasiuICM.Verified.TwoGroupTower.stageSection_comp_adjacentHom`
- `VasiuICM.Verified.TwoGroupTower.stageIncl_comp_adjacentHom`
- `VasiuICM.Verified.TwoGroupTower.lastEquiv` / `zeroEquiv` (defs; no axioms
  beyond the standard three via their `simp` lemmas)

---

# `#print axioms` for the principal theorems (iteration 11)

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  All report exactly
`[propext, Classical.choice, Quot.sound]` (except the pure group-theory lemma
`invariantSubring_mono_of_subgroup_le`, which is `[propext, Quot.sound]`).

Phase I — `RequestProject/Verified/SectionedQuadraticEtale.lean`:
- `VasiuICM.Verified.sectioned_quadratic_normalization_isEtale`  (Phase-I main target)
- `VasiuICM.Verified.adjoin_singleton_eq_top_of_normal`
- `VasiuICM.Verified.minpoly_frac_eq_quad`
- `VasiuICM.Verified.coords_mem_range`
- `VasiuICM.Verified.exists_fractionRing_coords`
- `VasiuICM.Verified.mem_base_of_natDegree_minpoly_le_one`
- `VasiuICM.Verified.adjoinRoot_liftHom_injective`
- `VasiuICM.Verified.adjoinRoot_liftHom_range`
- `VasiuICM.Verified.generator_not_in_base`
- `VasiuICM.Verified.one_e_linearIndependent`
- `VasiuICM.Verified.caseA_algebraMap_surjective`
- `VasiuICM.Verified.exists_unit_squareRoot`
- `VasiuICM.Verified.adjustedRoot_generates`

Phase II — `RequestProject/Verified/TwoGroupTower.lean`:
- `VasiuICM.Verified.invariantSubring_mono_of_subgroup_le`   ([propext, Quot.sound])
- `VasiuICM.Verified.fixedPoints_bot_eq_top`
- `VasiuICM.Verified.fixedPoints_top_eq_group`
- `VasiuICM.Verified.TwoGroupTower.invRing_mono`
- `VasiuICM.Verified.TwoGroupTower.invRing_last`
- `VasiuICM.Verified.TwoGroupTower.invRing_zero`
- `VasiuICM.Verified.TwoGroupTower.adjacentQuotient_card_eq_two`
- `VasiuICM.Verified.TwoGroupTower.exists_of_card`

# `#print axioms` for the principal theorems (iteration 10)

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`; all report exactly
`[propext, Classical.choice, Quot.sound]`.

New / corrected this iteration:

- `VasiuICM.Verified.fractionRing_squareRepresentative`
- `VasiuICM.Verified.fractionField_quadratic_squareclass_normalForm`
- `VasiuICM.Verified.exists_adjustedRoot`
- `VasiuICM.Verified.adjustedRoot_mem_normalization`
- `VasiuICM.Verified.ActualSectionedQuadraticNormalizationData.section_rules_out_vertical_squareclass`
- `VasiuICM.Verified.ActualSectionedQuadraticNormalizationData.sectioned_quadratic_squareclass_is_unramified`
  (main acceptance target, protocol §18)
- `VasiuICM.Verified.FiniteGroupQuotientData.fixedRingEquiv` (now uses the
  `algebraMap_injective` field; still `[propext, Classical.choice, Quot.sound]`)

Preserved (re-checked, unchanged axioms):

- `VasiuICM.Verified.quadratic_squareclass_normalForm`
- `VasiuICM.Verified.sectioned_second_case_contradiction`
- `VasiuICM.Verified.finite_twoGroup_has_indexTwo_subnormalSeries`
- `VasiuICM.Verified.primes_transitive_of_fixedRing`
- `VasiuICM.Verified.FiniteGaloisAlgebraData.primes_transitive`
- `VasiuICM.Verified.all_branches_etale_of_one`

---

# `#print axioms` for the principal theorems (iteration 9)

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`; all report exactly
`[propext, Classical.choice, Quot.sound]`.

- `VasiuICM.Verified.primes_transitive_of_fixedRing`
- `VasiuICM.Verified.FiniteGroupQuotientData.fixedRingEquiv`
- `VasiuICM.Verified.primeTransform_toAlgEquiv_eq_pointwise_smul`
- `VasiuICM.Verified.FiniteGaloisAlgebraData.primes_transitive`
- `VasiuICM.Verified.quadratic_squareclass_normalForm`
- `VasiuICM.Verified.even_counts_prod_isSquare`
- `VasiuICM.Verified.prod_eq_pow_mul_unit_of_forall_assoc`
- `VasiuICM.Verified.squareclass_rest_even_counts`
- `VasiuICM.Verified.sectioned_second_case_contradiction`
- `VasiuICM.Verified.finite_twoGroup_has_indexTwo_subnormalSeries`
- `VasiuICM.Verified.etale_of_purity_and_all_vertical_branches_etale` (renamed)

---

# `#print axioms` for the principal theorems (iteration 8)

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`; all report exactly
`[propext, Classical.choice, Quot.sound]`.

```
-- Verified/GaloisPropagation.lean
'VasiuICM.Verified.etaleAtPrime_primeTransform'                  [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.etaleAtPrime_of_same_galois_orbit'           [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.all_branches_etale_of_one'                   [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.primeTransform_comap'                        [propext, Classical.choice, Quot.sound]

-- Verified/GaloisElimination.lean
'VasiuICM.Verified.allVerticalBranchesEtale_of_galois_and_oneKummerLift'
                                                                [propext, Classical.choice, Quot.sound]

-- Conditional/GSTFiniteLevel.lean
'VasiuICM.Conditional.gst_preabelian_finiteLevel_conditional'   [propext, Classical.choice, Quot.sound]
```

# `#print axioms` for the principal theorems (iteration 7)

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  Only `propext`,
`Classical.choice`, `Quot.sound` (the standard Mathlib axioms) appear; there are
no custom axioms, `sorry`, `admit`, or `@[implemented_by]`.

## Concrete affine finite-cover layer (`RequestProject/Verified/`)

```
-- AffineEtaleLocus.lean
'VasiuICM.Verified.etaleAtPrime_of_equiv'              [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.notMem_nonEtaleLocus_iff'          [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.isEtaleAt_of_etaleAtPrime'         [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.etale_of_forall_etaleAtPrime'      [propext, Classical.choice, Quot.sound]

-- LocalKummerPresentation.lean
'VasiuICM.Verified.etaleAtPrime_of_localKummerPresentation'
                                                      [propext, Classical.choice, Quot.sound]

-- VerticalHeightOne.lean
'VasiuICM.Verified.nonEtalePrime_contains_uniformizer'
                                                      [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.heightOnePrimeContainingElement_isMinimalOver'
                                                      [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.heightOnePrimeContainingUniformizer_isMinimalOver'
                                                      [propext, Classical.choice, Quot.sound]

-- FiniteCoverElimination.lean
'VasiuICM.Verified.finiteEtale_of_purity_and_componentwise_kummer_lifts'
                                                      [propext, Classical.choice, Quot.sound]
```

## Conditional `GST` finite-level assembly (`RequestProject/Conditional/`)

```
-- GSTFiniteLevel.lean (invokes the affine elimination theorem)
'VasiuICM.Conditional.gst_finiteLevel_conditional'    [propext, Classical.choice, Quot.sound]
```

## Abstract Noetherian topology (`RequestProject/Foundations/NoetherianTopology.lean`)

```
'VasiuICM.Foundations.dense_meets_irreducibleComponent'   [propext, Classical.choice, Quot.sound]
'VasiuICM.Foundations.badLocus_eq_empty_of_dense_goodLocus'
                                                          [propext, Classical.choice, Quot.sound]
'VasiuICM.Foundations.good_of_dense_goodLocus'            [propext, Classical.choice, Quot.sound]
'VasiuICM.Foundations.verticalCodimOne_isXkComponent'     [propext, Classical.choice, Quot.sound]
```

## Separate local Kummer family (`RequestProject/Verified/SeparateKummerFamily.lean`)

```
'VasiuICM.Verified.good_everywhere_of_dense_separate_kummer_lifts'
                                                          [propext, Classical.choice, Quot.sound]
```

## Previously-verified local Kummer module (unchanged)

```
'VasiuICM.Verified.local_kummer_going_up'                     [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.generic_kummer_root_forces_exponent_zero'  [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.kummerAlgebra_isEtale_of_exponent_zero'    [propext, Classical.choice, Quot.sound]
'VasiuICM.Verified.kummer_specialization_forces_exponent_zero'[propext, Classical.choice, Quot.sound]
```

## `Open` interfaces (`def ... : Prop`, unproved — no axioms to print)

`VasiuICM.Open.GaloisPropagatesEtaleness`,
`VasiuICM.Open.SingleLiftGivesComponentwiseControl`,
`VasiuICM.Open.OrdinaryLiftsDenseAffine` are `Prop`-valued **definitions** stating
unproved interfaces; they are neither `theorem`s nor `axiom`s.

## Iteration 13 — adjacent quotient action & integrality
`#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for:
- `VasiuICM.Verified.TwoGroupTower.adjacentQuotientAction` (and `restrictedStageAction`, `restrictedStageHom`, `subgroupOf_le_ker`, `smul_mem_stage`, `adjacentQuotientAction_mk`)
- `VasiuICM.Verified.TwoGroupTower.adjacent_isInvariant`
- `VasiuICM.Verified.TwoGroupTower.adjacent_isIntegral`
No `sorry`/`admit`/custom axioms/unsafe declarations in the new files.

## 2026-07-15 completed-local additions

`isInvariant_baseChange_of_card_isUnit`, `factorIndexAction_isPretransitive`, `factorIndex_card_eq_one_or_two`, and the split/trivial factor equivalence and étaleness theorems use only `propext`, `Classical.choice`, and `Quot.sound`. No custom axiom, `sorry`, `admit`, unsafe declaration, or `@[implemented_by]` was added.

## Moonen tensor/root-string cone

The new root-string filtration iteration and `p`-nilpotence theorems, the
constructor into `RootVectorNilpotenceData`, and the bounded-filtration
truncated-exponential laws introduce no custom axioms.  Kernel axiom printing
for the advertised theorems is recorded in the Prompt 1 verification: only
standard permitted foundational axioms already used by Mathlib may appear.
The new source cone contains no `sorry`, `admit`, `unsafe`, `implemented_by`, or
custom `axiom` declaration.

## Generic root-`sl₂` and nilpotence-descent cone

The fraction-field, faithfully-flat, and injective base-change descent theorems
are proved in `Verified/EndomorphismNilpotenceDescent.lean`. The generic global
nilpotence theorem is conditional on the ordinary proposition
`IrreducibleRootSl2Nilpotence`, a precisely typed one-summand classification
statement rather than a Lean axiom or an integral/global nilpotence hypothesis.
The source-facing constructor derives its nilpotence field through that theorem
and the verified descent chain. `#print axioms` checks are included for every
new headline declaration; only Mathlib's permitted foundational axioms occur.

## Vasiu Lemma 3.1.6 cone

The following declarations use only permitted Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`):

- `SplitTorusCharacterMap.characterCokernel_isTorsion`;
- `SplitTorusCharacterMap.finite_characterCokernel_of_rationallyFullRank`;
- `SplitTorusCharacterMap.finiteFlatDiagonalizableKernel_of_rationallyFullRank`;
- `DerivedCentreGeometry.vasiu_lemma_3_1_6`.

The geometric inputs are explicit structure fields, not Lean axioms.  No
custom `axiom`, `unsafe`, or `implemented_by` declaration is introduced.

## Root one-parameter core

Headline theorems in `Verified/RootMatrixOneParameter.lean` use only standard Lean/Mathlib logical axioms (`propext`, `Classical.choice`, and `Quot.sound`). `rootSl2_closedOneParameter` additionally depends on the explicitly supplied `IrreducibleRootSl2Nilpotence` proposition and exact scheme interface values as theorem parameters, not file-level axioms. No new `axiom` declaration is introduced.

## Separated-spectrum and corrected root-family round

The five separated-spectrum headline declarations print only permitted
Mathlib/Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).  The
root-family compatibility and determinant-invertibility theorems use only
permitted axioms.  The final closed-immersion conclusions depend on explicitly
supplied affine/open interface values, not file-level axioms.

## AE.3 elementary `p`-Lie-recoverable torus core

The requested elementary headline declarations print only permitted
Lean/Mathlib axioms (`propext`, `Classical.choice`, and `Quot.sound`):

- `ElementaryPLieRecoverableData.elementary_pairwiseUnit`;
- `ElementaryPLieRecoverableData.elementary_splitSpectrum_annihilates`;
- `ElementaryPLieRecoverableData.elementaryPLieRecoverable_decomposition`;
- `ElementaryPLieRecoverableData.elementary_character_eq_of_differential_eq`.

No custom file-level axiom is introduced.

`RootCoordinateData.of_rootStringBasis` uses only permitted foundational axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

## AE.3 finite `p`-Lie-recoverable torus completion

The finite-family headline declarations
`generatorProjector_commute`, `jointProjector_mul_jointProjector`,
`jointProjector_sum_eq_one`, `pLieRecoverable_jointDecomposition`,
`pLieRecoverable_character_eq_of_all_differentials_eq`, and
`pLieRecoverable_tori_equal_of_lie_equal` print only permitted foundational
axioms (`propext`, `Classical.choice`, and `Quot.sound`).  No custom file-level
axiom is introduced; the final standard split-torus result is an explicit
structure value supplied as a theorem parameter.

### Mixed-range root-`sl₂` recovery (2026-08-02)
`BasedSl2StringData.positionSubmodule_eq_span_singleton` and
`sl2String_positionDecomposition` use only `propext`, `Classical.choice`, and
`Quot.sound`.  The rank-one kernel filtrations and string-position recovery are
proved.  Multi-root assembly is represented by the exact indexed
`StandardRootSignatureDescentInterface`; it concerns the explicitly defined
intersection submodules and is not a custom axiom.

### AE.3 split-torus endpoint repair
The final represented-torus interface now uses the canonical recovered common
integral decomposition and the actual action character on every joint spectral
summand.  Character equality is derived generatorwise from Lie differentials;
faithful represented-torus equality remains relative only to the standard
split-torus reconstruction theorem.  No construction of Vasiu's actual
standard subtori or numerical-bound verification is claimed.

### Bounded additive matrix-family polynomial infrastructure
`BoundedMatrixPolynomialFamily.eval_map` uses only standard Mathlib axioms
(as reported by `#print axioms`).  The file contains no assumptions packaged as axioms.  Its coefficient
extraction, bounded uniqueness, and arbitrary-extension-algebra natural-family
theorems are verified; actual represented Chevalley polynomial-family
construction remains open.

### Represented Lie-action semantic repair (2026-08-02)
The final interface is now `RepresentedSplitTorusLieAction`: each represented torus has actual generator endomorphisms, and its action character is tied to those operators by their action on the common generic basis.  Theorems `actionCharacter_eq_of_lieAction_eq_H` and `recoveredActionCharacter_eq_of_lieAction_eq` recover character functions from equality of these actual operators; `pLieRecoverable_tori_equal_of_lie_equal` then gives equality of faithful represented split tori relative only to the standard faithful-character reconstruction field.  The recovered joint decomposition is unchanged.  Construction of Vasiu's standard subtori, numerical bounds, the range `s ≤ p ≤ 2s`, root-subgroup reconstruction, and SGA 3 assembly remain open.

## Bounded additive-family uniqueness
The headline coefficient, nilpotence, truncated-exponential, and uniqueness theorems in `RequestProject.Verified.BoundedAdditiveMatrixFamily` use only `propext`, `Classical.choice`, and `Quot.sound`.

## Polynomially represented root-family adapter
`coordinatePolynomial_eq_universalPolynomial`,
`toBoundedMatrixPolynomialFamily_isAdditive`, and
`polynomiallyRepresentedRootFamily_eq_truncatedExponential` use only
`propext`, `Classical.choice`, and `Quot.sound`.  No bounded family, additive
polynomial identity, or truncated-exponential equality is stored as a source
data field.

## Integral Chevalley root-string adapter
The headline declarations in
`Conditional/IntegralChevalleyRootStrings.lean` are checked with `#print
axioms`.  They use only permitted foundational axioms (`propext`,
`Classical.choice`, and `Quot.sound`).  The divided-power formula, string bound,
factorial units, terminal unit coefficient, and affine/open criteria are
explicit theorem parameters or structure fields, not file-level axioms.

## Standard `SL₂` numerical bounds
`dimension_le_s`, `rootString_degree_lt_prime_of_dimension_le_s`, and
`standardSubtorus_nondivisible_of_two_mul_s_lt_p` use only permitted
foundational axioms.  No recoverability or torus equality is assumed.
`EasyRangeStandardSubtorusData.toPLieRecoverableTorusData` and
`ae3_torusRecovery_of_two_mul_s_lt_p` use only permitted foundational axioms.

### AE.3 normalized-root cone (2026-08-02)
`normalizedRootFamily_eq` and `normalizedRootFamilies_equal` use only
`propext`, `Classical.choice`, and `Quot.sound`.  No public SGA 3 or
reduced-overlap group-equality theorem remains.

## Timeout rescue axiom audit (2026-08-02)
The advertised rank-one, supplied-label finite-string, normalized-root,
square-zero conjugation, projector splitting, and projector replacement
results print only permitted foundational axioms (`propext`,
`Classical.choice`, and/or `Quot.sound`).  The former mixed-range torus and SGA 3
group-equality conclusions are no longer public.  Their exact missing inputs
are represented as conditional structures or markdown boundaries, not as new
axioms.

## Corrected AE.3 closure checks (2026-08-03)
The requested `#print axioms` checks for the `AUT^{ss}` special-fibre,
linearization/projector, actual nilpotent induction, amalgamated closure,
corrected reductive closure, and Moonen endpoints report only permitted
foundational axioms (`propext`, `Classical.choice`, and/or `Quot.sound`).  All
remaining SGA 3 and scheme-descent results are explicit structure parameters,
not file-level axioms.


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
- Claim 5.9.5: **proved for the formalized fixed-semantic classical source
  package, relative to named Deligne, PEL, reflex-field, integral-model, and
  central-extension theorems**.
- Residual preabelian passage: **assembled from the constructed good Hodge
  cover and four typed GST target interfaces; target geometry remains an exact
  source boundary**.

## Round M-CRYS 6G (2026-08-19)

`#print axioms` on the round's headline declarations —
`VasiuICM.moduleVectorGroup`, `VasiuICM.isVectorGroup_moduleVectorGroup`,
`VasiuICM.locallyFreeVectorGroupOfBasis`,
`Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.classify_eq`,
`...extVecRepresentationLocallyFree_universalExtension`,
`...RelativeH1ExtVecDatum.isUniversal_universalExtension`,
`...RelativeH1FreeModuleDatum.isUniversal_universalExtension`,
`...abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum`,
`...abelianSchemeUniversalVectorExtensionExists_of_h1Classification`,
`...abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule` —
reports `[propext, Classical.choice, Quot.sound]` only.  This is re-checked at
build time by `RequestProject/Audit/AbelianExtVecH1Guards.lean`.

# M-CRYS 6G-R — module vector groups over finite projective modules

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports
exactly `[propext, Classical.choice, Quot.sound]`:

- `VasiuICM.ModuleVectorGroup.gammaOver_restrictBase`
  (the round-6G `sorry`, now proved);
- `VasiuICM.ModuleVectorGroup.baseChangeIsoModule`;
- `VasiuICM.ModuleVectorGroup.localizationIsoModule`;
- `VasiuICM.isVectorGroupLocally_moduleVectorGroup`;
- `VasiuICM.locallyFreeVectorGroupOfFiniteProjective`;
- `Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum.isUniversal_universalExtension`;
- `Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule`.

The whole `RequestProject` source tree — including modules that
`RequestProject.Main` does not import — is now checked for genuine `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide` and `@[implemented_by]` by
`scripts/check_source_hygiene.py`, which fails the gate run; the current tree
reports zero occurrences.

# M-CRYS 6I — constancy into vector groups and `Hom(A, V) = 0`

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports
exactly `[propext, Classical.choice, Quot.sound]`:

- `AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop`;
- `VasiuICM.IsVectorGroup.isAffineHom`;
- `VasiuICM.IsVectorGroupLocally.isAffineHom`;
- `Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isAffine_carrier`;
- `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop`;
- `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop`;
- `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_structureSheafConstancy`;
- `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy`;
- `Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_structureSheafConstancy`;
- `Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_of_structureSheafConstancy`;
- `Va3.Dieudonne.Messing.isIso_appTop_of_structureSheafConstancy`;
- `Va3.Dieudonne.Messing.structureSheafConstancy_zeroVectorGroup`.

These checks are also enforced against the environment by
`RequestProject/Audit/AbelianConstancyGuards.lean`, so a regression fails the
build.  The classical theorem `f_*O_A = O_S` itself is *not* proved: it is the
named hypothesis `Va3.Dieudonne.Messing.StructureSheafConstancy`.

# M-CRYS 6K — Stacks 02VL

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports
exactly `[propext, Classical.choice, Quot.sound]`:

- `Module.Flat.of_faithfullyFlat_scalarTower`;
- `RingHom.Flat.of_comp_of_faithfullyFlat`;
- `AlgebraicGeometry.Flat.of_comp_of_surjective`;
- `Va3.Dieudonne.Messing.flatIsFppfLocalOnSource`;
- `Va3.Dieudonne.Messing.contractedProductQuotients_of_split_of_lfpLocal`;
- `Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split_of_lfpLocal`;
- `Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split_of_lfpLocal`.

Enforced against the environment by
`RequestProject/Audit/FlatFppfLocalOnSourceGuards.lean`.

# M-CRYS 6L — the unconditional split locus

Verified with Lean `v4.28.0` / Mathlib `v4.28.0`.  Each of the following reports
exactly `[propext, Classical.choice, Quot.sound]`:

- `Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_fppfLocalOnSource`;
- `Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_lfpLocalOnSource`;
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.projQ_eq`;
- `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs`;
- `Va3.Dieudonne.Messing.contractedProductQuotients_of_split`;
- `Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split`;
- `Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split`.

The three round-6K corollaries listed in the previous section were deleted in
round 6L (they became duplicates of the last three entries above).  Enforced
against the environment by
`RequestProject/Audit/SplitLocusUnconditionalGuards.lean`, which additionally
checks that neither `FlatIsFppfLocalOnSource` (Stacks 02VL) nor
`LocallyOfFinitePresentationIsFppfLocalOnSource` (Stacks 02VM) occurs in the
dependency closure of the split-locus theorems.

## Round M-CRYS 6Q — effective flat descent

Each of the following reports exactly `[propext, Classical.choice, Quot.sound]`
(`cofree` and `cofreeAlg` report the smaller `[propext, Quot.sound]`), and this
is re-checked at build time by
`RequestProject/Audit/FlatDescentEffectivityGuards.lean`:

- `VasiuICM.FlatDescent.DescentDatum.desc`
- `VasiuICM.FlatDescent.DescentDatum.compare`
- `VasiuICM.FlatDescent.DescentDatum.equiv`
- `VasiuICM.FlatDescent.AlgebraDescentDatum.descAlg`
- `VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv`
- `VasiuICM.FlatDescent.descAlgHom`
- `VasiuICM.FlatDescent.descAlgHom_naturality`
- `VasiuICM.FlatDescent.coverHom`
- `VasiuICM.FlatDescent.AlgebraDescentDatum.descendedScheme`
- `VasiuICM.FlatDescent.AlgebraDescentDatum.descendedHom`
- `VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso`
- `VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso_inv_fst`
- `VasiuICM.FlatDescent.cofree`
- `VasiuICM.FlatDescent.cofreeAlg`

## 2026-09-13 — Va3 6.2.3 fields `K` and `Q` at the corrected modular production

`#print axioms` for the new endpoints of
`RequestProject/Vasiu/StandardModularVa3BaseChangeCompatibility.lean`
(all `[propext, Classical.choice, Quot.sound]`):

- `VasiuICM.Va3SourceIntegralComponent.genericSemilinearMap_one`
- `VasiuICM.Va3SourceIntegralComponent.genericSemilinearMap_eq_of_subsingleton`
- `VasiuICM.Va3SourceIntegralComponent.targetAmbientMap_struct`
- `VasiuICM.Va3SourceIntegralComponent.targetAmbientMap_eq_of_proj`
- `VasiuICM.Va3SourceIntegralComponent.baseChangeCompatibility_of_subsingleton_of_proj`
- `VasiuICM.trivialGaloisBase_effectiveDescent`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3BaseChangeCompatibilityK`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3EffectiveGaloisComponentDescentQ`

## 2026-09-17 — Va3 6.2.3 fields `H`, `R`, `P`, `G` at the corrected compact open `H₀⁺`

`#print axioms` for the new endpoints (all `[propext, Classical.choice,
Quot.sound]`):

- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TargetComponentStabilizerDataHCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3HCorrected_deckLift_genericAction_ne_one`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3HCorrected_descendedStabilizerAction_ne_one`
- `VasiuICM.ICMGeometry.extendGenericAction_congr`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.descendedStabilizerAction_eq_deck`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TargetComponentCompactQuotientDataRCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3RCorrected_two_stage`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3RCorrected_proj_not_isIso`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.fullFiniteAdelicMap_correctedCompactOpen_mem`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.correctedAdjointFiniteLevel_eq_sup_image`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FiniteAdelicMapCompatibilityPCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_of_translate_isIso`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_generic_mono`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_deck_invariant_after_quotient`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_not_isEmpty`
- `VasiuICM.StandardModularVa3CorrectedFullCarrier.isFiniteLevelQuotient_levelThreeDeckStage`
- `VasiuICM.StandardModularVa3CorrectedFullCarrier.fullCarrierCorrectedProj_invariant`
- `VasiuICM.StandardModularVa3CorrectedFullCarrier.fullCarrierCorrectedProj_existsUnique`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3HCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3RCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3PCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3GCorrected`
- `VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerCorrected`

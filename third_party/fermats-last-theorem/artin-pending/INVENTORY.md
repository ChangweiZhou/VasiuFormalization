# Idelic Artin reciprocity port — module inventory

Donor: `anthropics/fermats-last-theorem` at `6e837e75355538c7f80bab5b956861e86c4eacc2`
(Lean 4.33.1 / Mathlib v4.33, Apache-2.0).  Target theorem:
`NumberField.exists_idelicArtinMap_ker_eq_and_surjective_and_eq_finprod_artinFrob_of_isAdmissibleModulusOfDegree_finrank`
(`Theorems/Thm_NumberField_exists_idelicArtinMap_…_finrank.lean`), together with the admissible-modulus
theorem `LanglandsTunnell.P2.Artin.exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd`.
Their donor import closure is listed below in dependency order (329 modules, excluding
`P2M/Util.lean`, which is the already-ported `RequestProject/External/FLT/P2MUtil.lean`).

* **ported** — compiles on Lean/Mathlib 4.28 and lives in
  `RequestProject/External/FLT/Artin/<same path>` (built with focused `lake build`; no `sorry`,
  axioms only `propext`, `Classical.choice`, `Quot.sound`);
* **pending** — the import-rewritten donor copy is in this directory at the same relative path,
  outside the `RequestProject` library so it does not enter the default build target.  Some
  pending files already carry partial `-- PORT:` edits.  Where a build was attempted, the
  first errors seen are quoted (they may predate later compatibility fixes and are a hint only).
  Pending modules without a note were never reached because a dependency fails.

## How to continue

1. Move a pending file back to `RequestProject/External/FLT/Artin/<path>` (its imports already
   point there and to `Compat`/`CompatPlaces`).
2. `nice -n 10 lake build RequestProject.External.FLT.Artin.<Module>`; fix with `-- PORT:` notes.
   Prefer local fixes; add shared backports to `CompatPlaces.lean` only (every change of a
   compat file rebuilds all ported modules).
3. Theorem wrappers carry the donor's `attribute [-instance] …` / `attribute [-simp] …` lists;
   names absent from the 4.28 environment must be dropped from those lists.
4. `tools/port.py` regenerates a pristine copy from a donor checkout (`tools/order*.txt` are the
   dependency orders; `tools/topo.py` recomputes them).

## Main blockers (Mathlib v4.29–v4.33 refactors missing from v4.28)

1. **Archimedean extension theory** — `AbsoluteValue.LiesOver` for infinite places, the
   `Algebra v.Completion w.Completion` structure and `Completion.finrank_eq_one_of_isUnramified` /
   `finrank_eq_two_of_isRamified`, `placesOver`: blocks `Def_M4aHerbrand_ArchSemilocal` and hence
   `GenuineBeta`, `GenuineTensorEquiv`, `GenuineDescent` (the last definition module needed to
   *state* the target theorem).
2. **`Rep` refounded on `Representation.IntertwiningMap`** (`Rep.ofHom`, `Rep.hom_ext`, new
   `Rep` structure): blocks `Def_GroupCohomology_RepPi`, `Def_GroupCohomology_TateCohomology`,
   `Def_Compat_Mathlib430` and the Tate/Herbrand-quotient layer.
3. **Localisation-based `Ideal.ramificationIdx`/`Ideal.inertiaDeg`** (`q.inertiaDeg R`,
   `inertiaDeg'_eq_inertiaDeg`): only the primed (classical) names are emulated.
4. **`Valuation.restrict`/`MonoidWithZeroHom.ValueGroup₀`**, `RestrictedProduct` units API,
   `IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_lt_of_integer` and friends: partially
   worked around locally (see `-- PORT:` notes in the ported modules).

## Table

| # | module (donor path) | lines | dependents in closure | status |
|---:|---|---:|---:|---|
| 1 | `Definitions/Def_NarrowRayClassGroup.lean` | 986 | 78 | ported |
| 2 | `Definitions/Def_LanglandsTunnell_ArtinFrobenius.lean` | 115 | 75 | ported |
| 3 | `Definitions/Def_M4aHerbrand_IdeleClassVocab.lean` | 114 | 117 | ported |
| 4 | `Definitions/Def_LanglandsTunnell_ArtinCoreCTM.lean` | 509 | 72 | ported |
| 5 | `Definitions/Def_PrimeNormIndex_AdmissibleExpAt.lean` | 52 | 27 | ported |
| 6 | `Definitions/Def_NormIndex_AdmissibleExpOfDegree.lean` | 79 | 16 | ported |
| 7 | `Definitions/Def_M4aHerbrand_AdeleBaseChange.lean` | 120 | 55 | ported |
| 8 | `Definitions/Def_NumberField_Extension.lean` | 198 | 55 | ported |
| 9 | `Definitions/Def_NumberField_InfiniteAdeleRing_BaseChangeData.lean` | 360 | 54 | ported |
| 10 | `Definitions/Def_M4aHerbrand_ArchSemilocal.lean` | 283 | 53 | pending: unknown namespace 'NumberField.LiesOver'; failed to synthesize instance of type class |
| 11 | `Definitions/Def_DedekindDomain_AdicValuation_InlineSpecific.lean` | 564 | 78 | ported |
| 12 | `Definitions/Def_Mathlib_RingTheory_Localization_BaseChange.lean` | 78 | 73 | ported |
| 13 | `Definitions/Def_DedekindDomain_IntegralClosure.lean` | 300 | 72 | ported |
| 14 | `Definitions/Def_Mathlib_IsModuleTopology.lean` | 510 | 72 | ported |
| 15 | `Definitions/Def_Mathlib_Algebra_Algebra_Hom.lean` | 140 | 73 | ported |
| 16 | `Definitions/Def_Mathlib_Topology_Algebra_UniformRing.lean` | 39 | 72 | ported |
| 17 | `Definitions/Def_Mathlib_RightActionInstances.lean` | 178 | 72 | ported |
| 18 | `Definitions/Def_DedekindDomain_Completion_BaseChange.lean` | 1159 | 71 | ported |
| 19 | `Definitions/Def_M4aHerbrand_FiniteConorm.lean` | 76 | 54 | ported |
| 20 | `Definitions/Def_M4aHerbrand_GenuineBeta.lean` | 35 | 52 | pending |
| 21 | `Definitions/Def_DedekindDomain_FiniteAdeleRing_TensorPi.lean` | 230 | 54 | ported |
| 22 | `Definitions/Def_Mathlib_Algebra_IsDirectLimit.lean` | 153 | 55 | ported |
| 23 | `Definitions/Def_Mathlib_Topology_Algebra_RestrictedProduct_Basic.lean` | 285 | 56 | ported |
| 24 | `Definitions/Def_DedekindDomain_FiniteAdeleRing_IsDirectLimitRestricted.lean` | 86 | 54 | ported |
| 25 | `Definitions/Def_DedekindDomain_FiniteAdeleRing_TensorRestrictedProduct.lean` | 235 | 53 | ported |
| 26 | `Definitions/Def_Mathlib_Topology_Algebra_RestrictedProduct_Equiv.lean` | 547 | 53 | ported |
| 27 | `Definitions/Def_M4aHerbrand_FiniteTensorEquiv.lean` | 383 | 52 | ported |
| 28 | `Definitions/Def_M4aHerbrand_GenuineTensorEquiv.lean` | 94 | 51 | pending |
| 29 | `Definitions/Def_NumberField_AdelicHaar.lean` | 205 | 53 | ported |
| 30 | `Definitions/Def_NumberField_AdelicBox.lean` | 537 | 52 | ported |
| 31 | `Definitions/Def_M4aHerbrand_ModuleTopologyBridge.lean` | 147 | 53 | ported |
| 32 | `Definitions/Def_M4aHerbrand_OpenMappingBridge.lean` | 75 | 52 | ported |
| 33 | `Definitions/Def_M4aHerbrand_AdeleTopologyFacts.lean` | 109 | 51 | ported |
| 34 | `Definitions/Def_M4aHerbrand_GenuineDescent.lean` | 103 | 50 | pending |
| 35 | `Definitions/Def_AutomorphicForm_AdelicLsXi.lean` | 55 | 19 | ported |
| 36 | `Definitions/Def_HeckeCharacter_FiniteOrder.lean` | 30 | 18 | pending: failed to synthesize instance of type class |
| 37 | `Definitions/Def_LanglandsTunnell_ExplicitLift.lean` | 25 | 15 | ported |
| 38 | `Definitions/Def_LanglandsTunnell_Lift48.lean` | 436 | 13 | pending |
| 39 | `Definitions/Def_AutomorphicForm_HeckeEigensystem.lean` | 112 | 14 | ported |
| 40 | `Definitions/Def_TaylorWiles_Primes.lean` | 106 | 10 | ported |
| 41 | `Definitions/Def_LanglandsTunnell_LiftTraceSeed.lean` | 102 | 13 | pending |
| 42 | `Definitions/Def_LanglandsTunnell_C8Character.lean` | 202 | 10 | pending |
| 43 | `P2M/Sol/S_LanglandsTunnell_Artin_exists_badPrimes_finrank_sup_adjoin_eq_mul_totient.lean` | 228 | 9 | pending: failed to synthesize |
| 44 | `Theorems/Thm_LanglandsTunnell_Artin_exists_badPrimes_finrank_sup_adjoin_eq_mul_totient.lean` | 15 | 8 | pending |
| 45 | `P2M/Sol/S_LanglandsTunnell_Artin_exists_artinFieldCore_exists_artinPairCore_of_isAdmissibleModulusOfDegree.lean` | 3778 | 7 | pending |
| 46 | `Theorems/Thm_LanglandsTunnell_Artin_exists_artinFieldCore_exists_artinPairCore_of_isAdmissibleModulusOfDegree.lean` | 26 | 6 | pending |
| 47 | `P2M/Sol/S_LanglandsTunnell_Artin_exists_Ni_eq_Ni_and_symbol_eq_of_artinPairCore.lean` | 3577 | 7 | pending |
| 48 | `Theorems/Thm_LanglandsTunnell_Artin_exists_Ni_eq_Ni_and_symbol_eq_of_artinPairCore.lean` | 19 | 6 | pending |
| 49 | `P2M/Sol/S_LanglandsTunnell_Artin_Ni_mem_normRaySubgroup_of_symbol_eq_one.lean` | 2446 | 7 | pending |
| 50 | `Theorems/Thm_LanglandsTunnell_Artin_Ni_mem_normRaySubgroup_of_symbol_eq_one.lean` | 18 | 6 | pending |
| 51 | `P2M/Sol/S_LanglandsTunnell_P2_Artin_normRaySubgroup_index_eq_of_anchors.lean` | 3083 | 7 | pending |
| 52 | `Theorems/Thm_LanglandsTunnell_P2_Artin_normRaySubgroup_index_eq_of_anchors.lean` | 22 | 6 | pending |
| 53 | `Definitions/Def_Mathlib_RingTheory_Ideal_Quotient_Basic.lean` | 10 | 41 | ported |
| 54 | `Definitions/Def_Mathlib_Topology_Algebra_Valued_WithZeroMulInt.lean` | 91 | 40 | pending: Unknown identifier 'valueGroup₀_equiv_withZeroMulInt'; Invalid rewrite argument: Expected an equality or iff proof or definition name, but '?m.149' is a value of typ |
| 55 | `Definitions/Def_Mathlib_LinearAlgebra_Countable.lean` | 15 | 40 | ported |
| 56 | `Definitions/Def_NumberField_Completion_Finite.lean` | 65 | 39 | pending |
| 57 | `Definitions/Def_NumberField_Completion_HenselianLocalRing.lean` | 168 | 38 | pending |
| 58 | `P2M/Sol/S_M4aHerbrand_adeleBaseChange_local_rigidity.lean` | 1455 | 37 | pending |
| 59 | `Theorems/Thm_M4aHerbrand_adeleBaseChange_local_rigidity.lean` | 20 | 36 | pending |
| 60 | `P2M/Sol/S_M4aHerbrand_valuation_norm_adicCompletion_eq_pow_inertiaDeg.lean` | 169 | 33 | pending |
| 61 | `Theorems/Thm_M4aHerbrand_valuation_norm_adicCompletion_eq_pow_inertiaDeg.lean` | 12 | 32 | pending |
| 62 | `P2M/Sol/S_M4aHerbrand_idelicNorm_levelCongr_and_realPos.lean` | 950 | 21 | pending |
| 63 | `Theorems/Thm_M4aHerbrand_idelicNorm_levelCongr_and_realPos.lean` | 39 | 20 | pending |
| 64 | `P2M/Sol/S_HeckeCharacter_isAdjuster_idelicNorm_of_isAdjuster.lean` | 52 | 19 | pending |
| 65 | `Theorems/Thm_HeckeCharacter_isAdjuster_idelicNorm_of_isAdjuster.lean` | 16 | 18 | pending |
| 66 | `P2M/Sol/S_M4aHerbrand_valuation_adelicNorm_eq_finprod_pow_inertiaDeg.lean` | 264 | 21 | pending |
| 67 | `Theorems/Thm_M4aHerbrand_valuation_adelicNorm_eq_finprod_pow_inertiaDeg.lean` | 16 | 20 | pending |
| 68 | `P2M/Sol/S_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit.lean` | 196 | 19 | pending |
| 69 | `Theorems/Thm_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit.lean` | 16 | 18 | pending |
| 70 | `Definitions/Def_M4aLocalCFT_VocabDefs.lean` | 53 | 54 | ported |
| 71 | `P2M/Sol/S_M4aLocalCFT_unitsDecomp_cohTrivial_of_inertia_eq_bot.lean` | 568 | 41 | pending: Unknown constant 'MonoidHom.finsetProd_apply'; Unknown constant 'MonoidHom.finsetProd_apply' |
| 72 | `Theorems/Thm_M4aLocalCFT_unitsDecomp_cohTrivial_of_inertia_eq_bot.lean` | 27 | 40 | pending |
| 73 | `Definitions/Def_Compat_Mathlib430.lean` | 340 | 32 | pending: failed to synthesize instance of type class; Failed to infer type of definition 'leftRegularFinsupp' |
| 74 | `P2M/Sol/S_M4aHerbrand_unitIdele_mem_idelicNorm_range.lean` | 4173 | 17 | pending |
| 75 | `Theorems/Thm_M4aHerbrand_unitIdele_mem_idelicNorm_range.lean` | 28 | 16 | pending |
| 76 | `Definitions/Def_IsDedekindDomain_FiniteUnitIdeles.lean` | 30 | 40 | ported |
| 77 | `P2M/Sol/S_IsDedekindDomain_FiniteAdeleRing_exists_monoidHom_units_classGroup_surjective_ker_eq.lean` | 372 | 25 | pending |
| 78 | `Theorems/Thm_IsDedekindDomain_FiniteAdeleRing_exists_monoidHom_units_classGroup_surjective_ker_eq.lean` | 10 | 24 | pending |
| 79 | `P2M/Sol/S_M4aHerbrand_sUnitQuot_fixedRank_eq.lean` | 8497 | 27 | pending |
| 80 | `Theorems/Thm_M4aHerbrand_sUnitQuot_fixedRank_eq.lean` | 45 | 26 | pending |
| 81 | `P2M/Sol/S_M4aHerbrand_sUnit_tateCard_mul_localDegreeProd.lean` | 6240 | 25 | pending |
| 82 | `Theorems/Thm_M4aHerbrand_sUnit_tateCard_mul_localDegreeProd.lean` | 42 | 24 | pending |
| 83 | `P2M/Sol/S_M4aHerbrand_subsingleton_ideleGaloisDescent.lean` | 734 | 33 | pending |
| 84 | `Theorems/Thm_M4aHerbrand_subsingleton_ideleGaloisDescent.lean` | 10 | 32 | pending |
| 85 | `Definitions/Def_GroupCohomology_RepPi.lean` | 49 | 60 | pending: Unknown constant 'Rep.ofHom'; Not a definitional equality: the left-hand side |
| 86 | `Definitions/Def_NumberField_PlaceAbove.lean` | 32 | 37 | ported |
| 87 | `Definitions/Def_NumberField_PlaceDecompositionAction.lean` | 271 | 55 | pending: Unknown constant 'WithVal.congr'; Unknown constant 'WithVal.congr' |
| 88 | `Definitions/Def_NumberField_FiniteSIdeleModule.lean` | 54 | 34 | pending |
| 89 | `Definitions/Def_GroupCohomology_TateCohomology.lean` | 154 | 58 | pending: Application type mismatch: The argument; Application type mismatch: The argument |
| 90 | `Definitions/Def_NumberField_PlaceTransport.lean` | 209 | 48 | ported |
| 91 | `P2M/Sol/S_NumberField_PlaceTransport_transport_one.lean` | 24 | 33 | pending |
| 92 | `Theorems/Thm_NumberField_PlaceTransport_transport_one.lean` | 10 | 32 | pending |
| 93 | `P2M/Sol/S_NumberField_PlaceTransport_transport_trans_transport.lean` | 32 | 33 | pending |
| 94 | `Theorems/Thm_NumberField_PlaceTransport_transport_trans_transport.lean` | 12 | 32 | pending |
| 95 | `P2M/Sol/S_NumberField_PlaceTransport_transport_eq_actRingEquiv.lean` | 14 | 33 | pending |
| 96 | `Theorems/Thm_NumberField_PlaceTransport_transport_eq_actRingEquiv.lean` | 12 | 32 | pending |
| 97 | `P2M/Sol/S_NumberField_PlaceTransport_stabilizer_eq_decomp.lean` | 36 | 33 | pending |
| 98 | `Theorems/Thm_NumberField_PlaceTransport_stabilizer_eq_decomp.lean` | 11 | 32 | pending |
| 99 | `P2M/Sol/S_NumberField_PlaceTransport_under_smul.lean` | 19 | 35 | pending |
| 100 | `Theorems/Thm_NumberField_PlaceTransport_under_smul.lean` | 10 | 34 | pending |
| 101 | `P2M/Sol/S_NumberField_PlaceTransport_orbit_eq_setOf_under_eq.lean` | 51 | 33 | pending |
| 102 | `Theorems/Thm_NumberField_PlaceTransport_orbit_eq_setOf_under_eq.lean` | 11 | 32 | pending |
| 103 | `P2M/Sol/S_NumberField_FiniteSIdele_exists_addEquiv_coind_localUnits.lean` | 216 | 29 | pending |
| 104 | `Theorems/Thm_NumberField_FiniteSIdele_exists_addEquiv_coind_localUnits.lean` | 20 | 28 | pending |
| 105 | `P2M/Sol/S_NumberField_FiniteSIdele_exists_addEquiv_coind_localIntegerUnits.lean` | 218 | 29 | pending |
| 106 | `Theorems/Thm_NumberField_FiniteSIdele_exists_addEquiv_coind_localIntegerUnits.lean` | 20 | 28 | pending |
| 107 | `P2M/Sol/S_Rep_natCard_kerModRange_eq_natCard_tate_of_addEquiv.lean` | 151 | 33 | pending |
| 108 | `Theorems/Thm_Rep_natCard_kerModRange_eq_natCard_tate_of_addEquiv.lean` | 14 | 32 | pending |
| 109 | `P2M/Sol/S_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv.lean` | 82 | 39 | pending |
| 110 | `Theorems/Thm_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv.lean` | 12 | 38 | pending |
| 111 | `P2M/Sol/S_GroupCohomology_RepPi_natCard_tateH0_obj_eq_prod_of_subsingleton.lean` | 20 | 37 | pending |
| 112 | `Theorems/Thm_GroupCohomology_RepPi_natCard_tateH0_obj_eq_prod_of_subsingleton.lean` | 12 | 36 | pending |
| 113 | `P2M/Sol/S_GroupCohomology_RepPi_nonempty_tateHneg1_obj_linearEquiv.lean` | 104 | 39 | pending |
| 114 | `Theorems/Thm_GroupCohomology_RepPi_nonempty_tateHneg1_obj_linearEquiv.lean` | 12 | 38 | pending |
| 115 | `P2M/Sol/S_GroupCohomology_RepPi_subsingleton_tateHneg1_obj.lean` | 16 | 37 | pending |
| 116 | `Theorems/Thm_GroupCohomology_RepPi_subsingleton_tateHneg1_obj.lean` | 12 | 36 | pending |
| 117 | `P2M/Sol/S_Rep_nonempty_tateH0_coind_linearEquiv.lean` | 144 | 37 | pending |
| 118 | `Theorems/Thm_Rep_nonempty_tateH0_coind_linearEquiv.lean` | 10 | 36 | pending |
| 119 | `P2M/Sol/S_Rep_nonempty_tateHneg1_coind_linearEquiv.lean` | 277 | 37 | pending |
| 120 | `Theorems/Thm_Rep_nonempty_tateHneg1_coind_linearEquiv.lean` | 10 | 36 | pending |
| 121 | `P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_isAdicComplete_adicCompletionIntegers.lean` | 111 | 45 | pending: Unknown constant 'MonoidWithZeroHom.ValueGroup₀.embedding'; Unknown constant 'MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective' |
| 122 | `Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_isAdicComplete_adicCompletionIntegers.lean` | 11 | 44 | pending |
| 123 | `P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_finite_residueField_adicCompletionIntegers.lean` | 124 | 45 | pending: Unknown constant 'IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring'; Unknown constant 'Valuation.restrict_lt_one_iff' |
| 124 | `Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_finite_residueField_adicCompletionIntegers.lean` | 11 | 44 | pending |
| 125 | `P2M/Sol/S_NumberField_PlaceDecomp_smul_algebraMap.lean` | 16 | 41 | pending |
| 126 | `Theorems/Thm_NumberField_PlaceDecomp_smul_algebraMap.lean` | 11 | 40 | pending |
| 127 | `P2M/Sol/S_NumberField_PlaceDecomp_faithfulSMul_decomp.lean` | 16 | 37 | pending |
| 128 | `Theorems/Thm_NumberField_PlaceDecomp_faithfulSMul_decomp.lean` | 10 | 36 | pending |
| 129 | `P2M/Sol/S_NumberField_PlaceDecomp_decompositionSubgroup_fixedPoints_eq_top.lean` | 26 | 37 | pending |
| 130 | `Theorems/Thm_NumberField_PlaceDecomp_decompositionSubgroup_fixedPoints_eq_top.lean` | 11 | 36 | pending |
| 131 | `P2M/Sol/S_NumberField_PlaceDecomp_exists_mulEquiv_decompositionSubgroup_fixedPoints.lean` | 29 | 35 | pending |
| 132 | `Theorems/Thm_NumberField_PlaceDecomp_exists_mulEquiv_decompositionSubgroup_fixedPoints.lean` | 14 | 34 | pending |
| 133 | `P2M/Sol/S_Rep_nonempty_tate_addEquiv_elementwise.lean` | 166 | 43 | pending |
| 134 | `Theorems/Thm_Rep_nonempty_tate_addEquiv_elementwise.lean` | 14 | 42 | pending |
| 135 | `P2M/Sol/S_M4aLocalCFT_herbrandQuotient_eq_one_of_cohTrivial_finiteIndex.lean` | 166 | 39 | ported |
| 136 | `Theorems/Thm_M4aLocalCFT_herbrandQuotient_eq_one_of_cohTrivial_finiteIndex.lean` | 17 | 38 | ported |
| 137 | `P2M/Sol/S_M4aLocalCFT_decompositionSubgroup_exists_integralNormalBasis.lean` | 232 | 41 | ported |
| 138 | `Theorems/Thm_M4aLocalCFT_decompositionSubgroup_exists_integralNormalBasis.lean` | 19 | 40 | ported |
| 139 | `P2M/Sol/S_M4aLocalCFT_unitsDecomp_exists_cohTrivial_finiteIndex.lean` | 756 | 39 | pending |
| 140 | `Theorems/Thm_M4aLocalCFT_unitsDecomp_exists_cohTrivial_finiteIndex.lean` | 20 | 38 | pending |
| 141 | `P2M/Sol/S_M4aLocalCFT_unitsDecomp_herbrandQuotient_eq_one.lean` | 95 | 37 | pending |
| 142 | `Theorems/Thm_M4aLocalCFT_unitsDecomp_herbrandQuotient_eq_one.lean` | 30 | 36 | pending |
| 143 | `P2M/Sol/S_M4aLocalCFT_fieldUnitsDecomp_herbrandQuotient_eq_card.lean` | 795 | 35 | pending |
| 144 | `Theorems/Thm_M4aLocalCFT_fieldUnitsDecomp_herbrandQuotient_eq_card.lean` | 31 | 34 | pending |
| 145 | `P2M/Sol/S_M4aLocalCFT_fieldUnitsDecomp_norm_ker_le_derive_range.lean` | 194 | 35 | pending: Unknown constant 'MonoidHom.finsetProd_apply' |
| 146 | `Theorems/Thm_M4aLocalCFT_fieldUnitsDecomp_norm_ker_le_derive_range.lean` | 12 | 34 | pending |
| 147 | `P2M/Sol/S_M4aLocalCFT_fieldUnitsDecomp_card_tateH0_eq_card.lean` | 44 | 33 | pending |
| 148 | `Theorems/Thm_M4aLocalCFT_fieldUnitsDecomp_card_tateH0_eq_card.lean` | 16 | 32 | pending |
| 149 | `P2M/Sol/S_NumberField_PlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1.lean` | 66 | 31 | pending |
| 150 | `Theorems/Thm_NumberField_PlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1.lean` | 15 | 30 | pending |
| 151 | `P2M/Sol/S_NumberField_PlaceDecomp_subsingleton_tate_integerUnits_of_unramified.lean` | 81 | 31 | pending |
| 152 | `Theorems/Thm_NumberField_PlaceDecomp_subsingleton_tate_integerUnits_of_unramified.lean` | 16 | 30 | pending |
| 153 | `P2M/Sol/S_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one.lean` | 61 | 31 | pending |
| 154 | `Theorems/Thm_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one.lean` | 14 | 30 | pending |
| 155 | `P2M/Sol/S_NumberField_FiniteSIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.lean` | 68 | 29 | pending |
| 156 | `Theorems/Thm_NumberField_FiniteSIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.lean` | 14 | 28 | pending |
| 157 | `P2M/Sol/S_NumberField_PlaceDecomp_card_over_mul_card_decomp_above.lean` | 140 | 29 | pending |
| 158 | `Theorems/Thm_NumberField_PlaceDecomp_card_over_mul_card_decomp_above.lean` | 12 | 28 | pending |
| 159 | `P2M/Sol/S_NumberField_PlaceTransport_transport_adicCompletionSemialgHom.lean` | 33 | 31 | pending |
| 160 | `Theorems/Thm_NumberField_PlaceTransport_transport_adicCompletionSemialgHom.lean` | 13 | 30 | pending |
| 161 | `P2M/Sol/S_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_snd_apply.lean` | 80 | 29 | pending |
| 162 | `Theorems/Thm_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_snd_apply.lean` | 14 | 28 | pending |
| 163 | `P2M/Sol/S_M4aHerbrand_finSIdeleFibreBox_tateCard_eq_localDegreeProd.lean` | 1380 | 27 | pending |
| 164 | `Theorems/Thm_M4aHerbrand_finSIdeleFibreBox_tateCard_eq_localDegreeProd.lean` | 89 | 26 | pending |
| 165 | `P2M/Sol/S_M4aHerbrand_finSIdele_tateCard_eq_localDegreeProd.lean` | 948 | 25 | pending |
| 166 | `Theorems/Thm_M4aHerbrand_finSIdele_tateCard_eq_localDegreeProd.lean` | 46 | 24 | pending |
| 167 | `Definitions/Def_NumberField_ArchimedeanIdeleModule.lean` | 164 | 40 | pending |
| 168 | `Definitions/Def_NumberField_InfinitePlaceTransport.lean` | 65 | 40 | ported |
| 169 | `P2M/Sol/S_NumberField_InfinitePlaceTransport_transport_one.lean` | 19 | 31 | pending |
| 170 | `Theorems/Thm_NumberField_InfinitePlaceTransport_transport_one.lean` | 9 | 30 | pending |
| 171 | `P2M/Sol/S_NumberField_InfinitePlaceTransport_transport_trans_transport.lean` | 27 | 31 | pending |
| 172 | `Theorems/Thm_NumberField_InfinitePlaceTransport_transport_trans_transport.lean` | 11 | 30 | pending |
| 173 | `P2M/Sol/S_NumberField_InfinitePlaceTransport_transport_eq_actRingEquiv.lean` | 12 | 31 | pending |
| 174 | `Theorems/Thm_NumberField_InfinitePlaceTransport_transport_eq_actRingEquiv.lean` | 10 | 30 | pending |
| 175 | `P2M/Sol/S_NumberField_ArchIdele_exists_addEquiv_coind_localUnits.lean` | 202 | 29 | pending |
| 176 | `Theorems/Thm_NumberField_ArchIdele_exists_addEquiv_coind_localUnits.lean` | 19 | 28 | pending |
| 177 | `P2M/Sol/S_NumberField_InfPlaceDecomp_extensionEmbedding_smul_of_ne_one.lean` | 40 | 33 | pending |
| 178 | `Theorems/Thm_NumberField_InfPlaceDecomp_extensionEmbedding_smul_of_ne_one.lean` | 12 | 32 | pending |
| 179 | `P2M/Sol/S_NumberField_InfPlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1.lean` | 174 | 31 | pending |
| 180 | `Theorems/Thm_NumberField_InfPlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1.lean` | 14 | 30 | pending |
| 181 | `P2M/Sol/S_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.lean` | 39 | 29 | pending |
| 182 | `Theorems/Thm_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.lean` | 14 | 28 | pending |
| 183 | `P2M/Sol/S_NumberField_InfPlaceDecomp_card_over_mul_card_decomp_above.lean` | 22 | 29 | pending |
| 184 | `Theorems/Thm_NumberField_InfPlaceDecomp_card_over_mul_card_decomp_above.lean` | 11 | 28 | pending |
| 185 | `P2M/Sol/S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion.lean` | 29 | 31 | pending |
| 186 | `Theorems/Thm_NumberField_InfinitePlaceTransport_transport_algebraMap_completion.lean` | 12 | 30 | pending |
| 187 | `P2M/Sol/S_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_fst_apply.lean` | 94 | 29 | pending |
| 188 | `Theorems/Thm_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_fst_apply.lean` | 13 | 28 | pending |
| 189 | `P2M/Sol/S_M4aHerbrand_infiniteIdeleFibre_tateCard_eq_localDegreeProd.lean` | 899 | 27 | pending |
| 190 | `Theorems/Thm_M4aHerbrand_infiniteIdeleFibre_tateCard_eq_localDegreeProd.lean` | 61 | 26 | pending |
| 191 | `P2M/Sol/S_M4aHerbrand_infiniteIdele_tateCard_eq_localDegreeProd.lean` | 437 | 25 | pending |
| 192 | `Theorems/Thm_M4aHerbrand_infiniteIdele_tateCard_eq_localDegreeProd.lean` | 36 | 24 | pending |
| 193 | `P2M/Sol/S_M4aHerbrand_exists_adeleBaseChange_normCoset_index_ne_zero_and_finrank_dvd.lean` | 10863 | 23 | pending |
| 194 | `Theorems/Thm_M4aHerbrand_exists_adeleBaseChange_normCoset_index_ne_zero_and_finrank_dvd.lean` | 17 | 22 | pending |
| 195 | `P2M/Sol/S_M4aHerbrand_ideleClass_normCoset_index_ne_zero_and_finrank_dvd.lean` | 68 | 21 | pending |
| 196 | `Theorems/Thm_M4aHerbrand_ideleClass_normCoset_index_ne_zero_and_finrank_dvd.lean` | 19 | 20 | pending |
| 197 | `P2M/Sol/S_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree.lean` | 32 | 9 | pending |
| 198 | `Theorems/Thm_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree.lean` | 14 | 8 | pending |
| 199 | `P2M/Sol/S_NumberField_NormIndex_ideleFirstIneqData_unitIdeles_le_range_of_isCyclic_of_finrank_dvd.lean` | 104 | 7 | pending |
| 200 | `Theorems/Thm_NumberField_NormIndex_ideleFirstIneqData_unitIdeles_le_range_of_isCyclic_of_finrank_dvd.lean` | 30 | 6 | pending |
| 201 | `P2M/Sol/S_M4aKummer_normClassIndex_dvd_mul_of_tower.lean` | 578 | 11 | pending |
| 202 | `Theorems/Thm_M4aKummer_normClassIndex_dvd_mul_of_tower.lean` | 27 | 10 | pending |
| 203 | `Definitions/Def_IsDedekindDomain_FiniteUnitIdelesOutside.lean` | 62 | 29 | ported |
| 204 | `Definitions/Def_NumberField_IdeleBox.lean` | 171 | 22 | pending |
| 205 | `P2M/Sol/S_ClassGroup_exists_finset_forall_exists_mk0_eq_of_dvd.lean` | 18 | 15 | ported |
| 206 | `Theorems/Thm_ClassGroup_exists_finset_forall_exists_mk0_eq_of_dvd.lean` | 10 | 14 | ported |
| 207 | `P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_Extension_finrank_adicCompletion_eq_one_of_pow_eq.lean` | 339 | 17 | pending |
| 208 | `Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_Extension_finrank_adicCompletion_eq_one_of_pow_eq.lean` | 14 | 16 | pending |
| 209 | `P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_Extension_inertia_eq_bot_of_forall_pow_eq.lean` | 379 | 15 | pending |
| 210 | `Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_Extension_inertia_eq_bot_of_forall_pow_eq.lean` | 15 | 14 | pending |
| 211 | `P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_Extension_inertia_eq_bot_of_pow_eq.lean` | 369 | 17 | pending |
| 212 | `Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_Extension_inertia_eq_bot_of_pow_eq.lean` | 15 | 16 | pending |
| 213 | `P2M/Sol/S_KummerTheory_algEquiv_eq_one_of_forall_apply_eq_of_isSplittingField.lean` | 27 | 15 | ported |
| 214 | `Theorems/Thm_KummerTheory_algEquiv_eq_one_of_forall_apply_eq_of_isSplittingField.lean` | 9 | 14 | ported |
| 215 | `P2M/Sol/S_KummerTheory_isGalois_and_commute_and_pow_eq_one_of_isSplittingField_prod_X_pow_sub_C.lean` | 81 | 15 | ported |
| 216 | `Theorems/Thm_KummerTheory_isGalois_and_commute_and_pow_eq_one_of_isSplittingField_prod_X_pow_sub_C.lean` | 9 | 14 | ported |
| 217 | `P2M/Sol/S_M4aHerbrand_AdeleBaseChange_mem_range_idelicNorm_of_forall_exists_norm_eq.lean` | 661 | 19 | pending |
| 218 | `Theorems/Thm_M4aHerbrand_AdeleBaseChange_mem_range_idelicNorm_of_forall_exists_norm_eq.lean` | 25 | 18 | pending |
| 219 | `P2M/Sol/S_IsDedekindDomain_HeightOneSpectrum_Extension_exists_norm_eq_of_inertia_eq_bot.lean` | 450 | 19 | pending |
| 220 | `Theorems/Thm_IsDedekindDomain_HeightOneSpectrum_Extension_exists_norm_eq_of_inertia_eq_bot.lean` | 13 | 18 | pending |
| 221 | `P2M/Sol/S_M4aHerbrand_AdeleBaseChange_ideleBox_le_range_idelicNorm.lean` | 165 | 17 | pending |
| 222 | `Theorems/Thm_M4aHerbrand_AdeleBaseChange_ideleBox_le_range_idelicNorm.lean` | 24 | 16 | pending |
| 223 | `P2M/Sol/S_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit.lean` | 49 | 15 | pending |
| 224 | `Theorems/Thm_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit.lean` | 13 | 14 | pending |
| 225 | `P2M/Sol/S_IsDedekindDomain_FiniteAdeleRing_unitIdelesOutside_sup_range_eq_top.lean` | 216 | 17 | pending |
| 226 | `Theorems/Thm_IsDedekindDomain_FiniteAdeleRing_unitIdelesOutside_sup_range_eq_top.lean` | 16 | 16 | pending |
| 227 | `P2M/Sol/S_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top.lean` | 40 | 15 | pending |
| 228 | `Theorems/Thm_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top.lean` | 15 | 14 | pending |
| 229 | `P2M/Sol/S_NumberField_AdeleRing_relIndex_ideleBox_unitIdelesOutside.lean` | 169 | 15 | pending |
| 230 | `Theorems/Thm_NumberField_AdeleRing_relIndex_ideleBox_unitIdelesOutside.lean` | 13 | 14 | pending |
| 231 | `P2M/Sol/S_NumberField_InfinitePlace_isUnramifiedIn_of_pow_eq.lean` | 91 | 17 | pending: 'simp' made no progress |
| 232 | `Theorems/Thm_NumberField_InfinitePlace_isUnramifiedIn_of_pow_eq.lean` | 12 | 16 | pending |
| 233 | `P2M/Sol/S_NumberField_AdeleRing_principalIdeles_sup_ideleBox_eq_top.lean` | 101 | 17 | pending |
| 234 | `Theorems/Thm_NumberField_AdeleRing_principalIdeles_sup_ideleBox_eq_top.lean` | 22 | 16 | pending |
| 235 | `P2M/Sol/S_NumberField_exists_pow_eq_of_forall_mem_range_powMonoidHom.lean` | 132 | 15 | pending |
| 236 | `Theorems/Thm_NumberField_exists_pow_eq_of_forall_mem_range_powMonoidHom.lean` | 30 | 14 | pending |
| 237 | `P2M/Sol/S_M4aHerbrand_finrank_sUnit_eq_univ.lean` | 388 | 17 | pending: failed to synthesize instance of type class; failed to synthesize instance of type class |
| 238 | `Theorems/Thm_M4aHerbrand_finrank_sUnit_eq_univ.lean` | 12 | 16 | pending |
| 239 | `P2M/Sol/S_MonoidHom_index_range_powMonoidHom_eq_mul_of_exact.lean` | 55 | 21 | ported |
| 240 | `Theorems/Thm_MonoidHom_index_range_powMonoidHom_eq_mul_of_exact.lean` | 10 | 20 | ported |
| 241 | `P2M/Sol/S_CommGroup_index_range_powMonoidHom_eq_pow_finrank.lean` | 63 | 17 | ported |
| 242 | `Theorems/Thm_CommGroup_index_range_powMonoidHom_eq_pow_finrank.lean` | 8 | 16 | ported |
| 243 | `P2M/Sol/S_NumberField_natCard_sUnit_quotient_range_powMonoidHom.lean` | 136 | 15 | pending |
| 244 | `Theorems/Thm_NumberField_natCard_sUnit_quotient_range_powMonoidHom.lean` | 10 | 14 | pending |
| 245 | `Definitions/Def_LocalRing_PrincipalUnits.lean` | 34 | 36 | ported |
| 246 | `P2M/Sol/S_IsDiscreteValuationRing_exists_mem_principalUnits_pow_eq.lean` | 140 | 23 | ported |
| 247 | `Theorems/Thm_IsDiscreteValuationRing_exists_mem_principalUnits_pow_eq.lean` | 12 | 22 | pending |
| 248 | `P2M/Sol/S_IsDiscreteValuationRing_eq_one_of_pow_eq_one_of_mem_principalUnits.lean` | 77 | 23 | ported |
| 249 | `Theorems/Thm_IsDiscreteValuationRing_eq_one_of_pow_eq_one_of_mem_principalUnits.lean` | 11 | 22 | pending |
| 250 | `P2M/Sol/S_IsLocalRing_exists_mem_principalUnits_coe_sub_one_eq.lean` | 19 | 27 | ported |
| 251 | `Theorems/Thm_IsLocalRing_exists_mem_principalUnits_coe_sub_one_eq.lean` | 10 | 26 | pending |
| 252 | `P2M/Sol/S_IsDiscreteValuationRing_relIndex_principalUnits_succ.lean` | 66 | 25 | pending |
| 253 | `Theorems/Thm_IsDiscreteValuationRing_relIndex_principalUnits_succ.lean` | 10 | 24 | pending |
| 254 | `P2M/Sol/S_IsDiscreteValuationRing_relIndex_principalUnits_add.lean` | 20 | 23 | pending |
| 255 | `Theorems/Thm_IsDiscreteValuationRing_relIndex_principalUnits_add.lean` | 10 | 22 | pending |
| 256 | `P2M/Sol/S_IsDiscreteValuationRing_natCard_quotient_maximalIdeal_pow.lean` | 56 | 25 | ported |
| 257 | `Theorems/Thm_IsDiscreteValuationRing_natCard_quotient_maximalIdeal_pow.lean` | 8 | 24 | ported |
| 258 | `P2M/Sol/S_IsLocalRing_principalUnits_one_eq_ker_map_residue.lean` | 14 | 25 | ported |
| 259 | `Theorems/Thm_IsLocalRing_principalUnits_one_eq_ker_map_residue.lean` | 9 | 24 | pending |
| 260 | `P2M/Sol/S_IsLocalRing_index_principalUnits_one.lean` | 16 | 23 | pending |
| 261 | `Theorems/Thm_IsLocalRing_index_principalUnits_one.lean` | 9 | 22 | pending |
| 262 | `P2M/Sol/S_IsDiscreteValuationRing_index_range_powMonoidHom_units_eq.lean` | 125 | 21 | pending |
| 263 | `Theorems/Thm_IsDiscreteValuationRing_index_range_powMonoidHom_units_eq.lean` | 11 | 20 | pending |
| 264 | `P2M/Sol/S_NumberField_natCard_units_adicCompletionIntegers_quotient_range_powMonoidHom.lean` | 66 | 19 | pending |
| 265 | `Theorems/Thm_NumberField_natCard_units_adicCompletionIntegers_quotient_range_powMonoidHom.lean` | 12 | 18 | pending |
| 266 | `P2M/Sol/S_NumberField_natCard_units_adicCompletion_quotient_range_powMonoidHom.lean` | 165 | 17 | pending |
| 267 | `Theorems/Thm_NumberField_natCard_units_adicCompletion_quotient_range_powMonoidHom.lean` | 12 | 16 | pending |
| 268 | `P2M/Sol/S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isComplex.lean` | 33 | 17 | ported |
| 269 | `Theorems/Thm_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isComplex.lean` | 8 | 16 | ported |
| 270 | `P2M/Sol/S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isReal.lean` | 66 | 17 | ported |
| 271 | `Theorems/Thm_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isReal.lean` | 9 | 16 | ported |
| 272 | `P2M/Sol/S_NumberField_prod_natCard_adicCompletionIntegers_quotient_span_natCast_eq_pow_finrank.lean` | 124 | 17 | pending |
| 273 | `Theorems/Thm_NumberField_prod_natCard_adicCompletionIntegers_quotient_span_natCast_eq_pow_finrank.lean` | 13 | 16 | pending |
| 274 | `P2M/Sol/S_NumberField_prod_natCard_units_adicCompletion_quotient_range_powMonoidHom_mul_prod_infinitePlace_eq_pow.lean` | 82 | 15 | pending |
| 275 | `Theorems/Thm_NumberField_prod_natCard_units_adicCompletion_quotient_range_powMonoidHom_mul_prod_infinitePlace_eq_pow.lean` | 16 | 14 | pending |
| 276 | `P2M/Sol/S_NumberField_PrimeNormIndex_secondInequalityCTM_of_primitiveRoots.lean` | 8430 | 13 | pending |
| 277 | `Theorems/Thm_NumberField_PrimeNormIndex_secondInequalityCTM_of_primitiveRoots.lean` | 23 | 12 | pending |
| 278 | `P2M/Sol/S_NumberField_PrimeNormIndex_secondInequalityCTM_of_finrank_eq_prime.lean` | 4220 | 11 | pending |
| 279 | `Theorems/Thm_NumberField_PrimeNormIndex_secondInequalityCTM_of_finrank_eq_prime.lean` | 24 | 10 | pending |
| 280 | `P2M/Sol/S_NumberField_PrimeNormIndex_ideleFirstIneqDataAt_of_finrank_eq_prime.lean` | 104 | 11 | pending |
| 281 | `Theorems/Thm_NumberField_PrimeNormIndex_ideleFirstIneqDataAt_of_finrank_eq_prime.lean` | 21 | 10 | pending |
| 282 | `P2M/Sol/S_M4aKummer_normClassIndex_dvd_card_aut_of_prime_pow.lean` | 248 | 9 | pending |
| 283 | `Theorems/Thm_M4aKummer_normClassIndex_dvd_card_aut_of_prime_pow.lean` | 23 | 8 | pending |
| 284 | `P2M/Sol/S_M4aKummer_normClassIndex_dvd_card_aut_of_isSolvable.lean` | 147 | 7 | pending |
| 285 | `Theorems/Thm_M4aKummer_normClassIndex_dvd_card_aut_of_isSolvable.lean` | 23 | 6 | pending |
| 286 | `P2M/Sol/S_LanglandsTunnell_Artin_artinSymbol_surjective_and_ker_eq_normRaySubgroup_of_isAdmissibleModulusOfDegree.lean` | 1627 | 5 | pending |
| 287 | `Theorems/Thm_LanglandsTunnell_Artin_artinSymbol_surjective_and_ker_eq_normRaySubgroup_of_isAdmissibleModulusOfDegree.lean` | 22 | 4 | pending |
| 288 | `P2M/Sol/S_LanglandsTunnell_Artin_artinSymbol_surjective_and_ker_eq_normRaySubgroup_of_pow_eq_one_of_isAdmissibleModulusOfDegree.lean` | 879 | 3 | pending |
| 289 | `Theorems/Thm_LanglandsTunnell_Artin_artinSymbol_surjective_and_ker_eq_normRaySubgroup_of_pow_eq_one_of_isAdmissibleModulusOfDegree.lean` | 22 | 2 | pending |
| 290 | `P2M/Sol/S_HeckeCharacter_mem_iff_forall_valued_algebraMap_finiteAdeleRing_le.lean` | 54 | 7 | pending |
| 291 | `Theorems/Thm_HeckeCharacter_mem_iff_forall_valued_algebraMap_finiteAdeleRing_le.lean` | 14 | 6 | pending |
| 292 | `P2M/Sol/S_HeckeCharacter_archRealProjTau_unitsMap_algebraMap.lean` | 20 | 9 | pending |
| 293 | `Theorems/Thm_HeckeCharacter_archRealProjTau_unitsMap_algebraMap.lean` | 12 | 8 | pending |
| 294 | `P2M/Sol/S_HeckeCharacter_archSign_unitsMap_algebraMap_mul_iff.lean` | 27 | 7 | pending |
| 295 | `Theorems/Thm_HeckeCharacter_archSign_unitsMap_algebraMap_mul_iff.lean` | 13 | 6 | pending |
| 296 | `P2M/Sol/S_HeckeCharacter_exists_ne_zero_sub_one_mem_forall_pos_iff.lean` | 154 | 7 | pending |
| 297 | `Theorems/Thm_HeckeCharacter_exists_ne_zero_sub_one_mem_forall_pos_iff.lean` | 12 | 6 | pending |
| 298 | `P2M/Sol/S_HeckeCharacter_exists_forall_dvd_valued_mul_inv_eq_one_and_le.lean` | 147 | 7 | pending |
| 299 | `Theorems/Thm_HeckeCharacter_exists_forall_dvd_valued_mul_inv_eq_one_and_le.lean` | 17 | 6 | pending |
| 300 | `P2M/Sol/S_HeckeCharacter_exists_isAdjuster.lean` | 70 | 5 | pending |
| 301 | `Theorems/Thm_HeckeCharacter_exists_isAdjuster.lean` | 12 | 4 | pending |
| 302 | `P2M/Sol/S_Deep_NTSupply_count_coe_finprod_primeUnit_zpow.lean` | 26 | 21 | pending |
| 303 | `Theorems/Thm_Deep_NTSupply_count_coe_finprod_primeUnit_zpow.lean` | 15 | 20 | pending |
| 304 | `P2M/Sol/S_HeckeCharacter_count_coe_fadContentHom.lean` | 18 | 19 | pending |
| 305 | `Theorems/Thm_HeckeCharacter_count_coe_fadContentHom.lean` | 14 | 18 | pending |
| 306 | `P2M/Sol/S_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap.lean` | 54 | 7 | pending |
| 307 | `Theorems/Thm_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap.lean` | 14 | 6 | pending |
| 308 | `P2M/Sol/S_HeckeCharacter_fracRelNormUnit_fadContentHom_projFin_unitsMap_algebraMap.lean` | 101 | 5 | pending |
| 309 | `Theorems/Thm_HeckeCharacter_fracRelNormUnit_fadContentHom_projFin_unitsMap_algebraMap.lean` | 15 | 4 | pending |
| 310 | `P2M/Sol/S_LanglandsTunnell_P2_Artin_mem_unitIdeles_of_placeOrd_eq_zero_of_isAdjuster_one.lean` | 23 | 5 | pending |
| 311 | `Theorems/Thm_LanglandsTunnell_P2_Artin_mem_unitIdeles_of_placeOrd_eq_zero_of_isAdjuster_one.lean` | 13 | 4 | pending |
| 312 | `P2M/Sol/S_HeckeCharacter_exists_isAdjuster_one_and_fadContentHom_projFin_eq.lean` | 111 | 5 | pending |
| 313 | `Theorems/Thm_HeckeCharacter_exists_isAdjuster_one_and_fadContentHom_projFin_eq.lean` | 14 | 4 | pending |
| 314 | `P2M/Sol/S_HeckeCharacter_fadContentHom_mem_coprimeToModulus_iff.lean` | 14 | 7 | pending |
| 315 | `Theorems/Thm_HeckeCharacter_fadContentHom_mem_coprimeToModulus_iff.lean` | 13 | 6 | pending |
| 316 | `P2M/Sol/S_HeckeCharacter_fadContentHom_projFin_mem_coprimeToModulus_of_isAdjuster_one.lean` | 19 | 5 | pending |
| 317 | `Theorems/Thm_HeckeCharacter_fadContentHom_projFin_mem_coprimeToModulus_of_isAdjuster_one.lean` | 11 | 4 | pending |
| 318 | `P2M/Sol/S_LanglandsTunnell_P2_Artin_exists_mulEquiv_quotient_normRaySubgroup_apply_eq_contents_of_anchors.lean` | 450 | 3 | pending |
| 319 | `Theorems/Thm_LanglandsTunnell_P2_Artin_exists_mulEquiv_quotient_normRaySubgroup_apply_eq_contents_of_anchors.lean` | 27 | 2 | pending |
| 320 | `P2M/Sol/S_LanglandsTunnell_P2_Artin_unitIdeles_le_range_idelicNorm_of_isAdmissibleModulusOfDegree.lean` | 49 | 3 | pending |
| 321 | `Theorems/Thm_LanglandsTunnell_P2_Artin_unitIdeles_le_range_idelicNorm_of_isAdmissibleModulusOfDegree.lean` | 15 | 2 | pending |
| 322 | `P2M/Sol/S_HeckeCharacter_raySymbolUnitsHom_fadContentHom.lean` | 16 | 5 | pending |
| 323 | `Theorems/Thm_HeckeCharacter_raySymbolUnitsHom_fadContentHom.lean` | 13 | 4 | pending |
| 324 | `P2M/Sol/S_LanglandsTunnell_P2_Artin_artinSymbol_fadContentHom.lean` | 17 | 3 | pending |
| 325 | `Theorems/Thm_LanglandsTunnell_P2_Artin_artinSymbol_fadContentHom.lean` | 15 | 2 | pending |
| 326 | `P2M/Sol/S_NumberField_exists_idelicArtinMap_ker_eq_and_surjective_and_eq_finprod_artinFrob_of_isAdmissibleModulusOfDegree_finrank.lean` | 77 | 1 | pending |
| 327 | `Theorems/Thm_NumberField_exists_idelicArtinMap_ker_eq_and_surjective_and_eq_finprod_artinFrob_of_isAdmissibleModulusOfDegree_finrank.lean` | 22 | 0 | pending |
| 328 | `P2M/Sol/S_LanglandsTunnell_P2_Artin_exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd.lean` | 30 | 1 | ported |
| 329 | `Theorems/Thm_LanglandsTunnell_P2_Artin_exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd.lean` | 14 | 0 | ported |

Total: 329 modules; ported 69; pending 260.

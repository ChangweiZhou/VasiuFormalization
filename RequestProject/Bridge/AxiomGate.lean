import RequestProject.Bridge.TauCeti
import RequestProject.Bridge.TauCetiArtin
import RequestProject.Bridge.TauCetiLevelThree
import RequestProject.Bridge.TauCetiLevelThreeProduct
import RequestProject.Bridge.TauCetiLevelThreeModuli
import RequestProject.Bridge.TauCetiCMLattice
import RequestProject.Bridge.TauCetiTorsionAlgebraic
import RequestProject.Bridge.TauCetiAnalyticIsogenyDescent
import RequestProject.Bridge.CMQuadraticPowerBasis
import RequestProject.Bridge.CMFrobeniusPlace
import RequestProject.Bridge.CMFrobeniusExists
import RequestProject.Bridge.CMChebotarevFrob
import RequestProject.Bridge.CMFrobeniusPremises
import RequestProject.Bridge.CMFrobeniusLevel
import RequestProject.Bridge.CMRayClass
import RequestProject.Bridge.CMRatAdeles
import RequestProject.Bridge.CMConjugateLattice
import RequestProject.Bridge.CMNumberFieldDescent
import RequestProject.Bridge.CMLevelConstant
import RequestProject.Bridge.CMScalarDiffCoeff
import RequestProject.Bridge.CMSigmaComplex
import RequestProject.Bridge.CMSigmaGlobal
import RequestProject.Bridge.CMSigmaTransfer
import RequestProject.Bridge.CMDecompositionFrob
import RequestProject.Bridge.CMLatticePrime
import RequestProject.Bridge.CMAnalyticSigma
import RequestProject.Bridge.CMTorsionPoints

/-!
# Step 5A: Bridge Axiom Gate

Centralized `#print axioms` gate verifying that every exported theorem from `RequestProject/Bridge/*`
consumed by `RequestProject/Vasiu/*` and `RequestProject/Va3/*` depends solely on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `PaperLib` private axiom leakage
(in particular for `CMConjugateLattice.lean`, which imports `PaperLib.NumberTheory.ClassFieldHecke.*`).
-/

-- TauCeti core & level-three moduli bridges
#print axioms VasiuICM.TauCetiBridge.gammaNaiveThree_representableBy
#print axioms TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRepresentableBy
#print axioms TauCeti.ClassFieldTheory.ideleClassArtinMap_surjective
#print axioms TauCeti.Shimura.PureDatum.SpecialPair
#print axioms VasiuICM.TauCetiBridge.finiteAdeleTensorHom
#print axioms VasiuICM.TauCetiBridge.finiteArtinMap
#print axioms VasiuICM.TauCetiBridge.exists_coordinateRingEquiv
#print axioms VasiuICM.TauCetiBridge.exists_classifyingHom
#print axioms VasiuICM.TauCetiBridge.exists_universalFamily_comparison
#print axioms VasiuICM.TauCetiBridge.existsUnique_levelThree

-- TauCeti CM & torsion bridges
#print axioms VasiuICM.CanonicalShimuraModel.isIntegral_j_latticePair
#print axioms VasiuICM.CanonicalShimuraModel.exists_numberField_model_latticePair
#print axioms VasiuICM.TauCetiBridge.isIntegral_weierstrassP_of_torsion
#print axioms VasiuICM.TauCetiBridge.fieldPullback_genericY_eq₂

-- Stacks & Mathlib bridges (including Step 7 StacksFiniteFlat)

-- CM & Class Field Theory bridges
#print axioms VasiuICM.TauCetiBridge.QuadraticPowerBasis.exists_powerBasis_quadratic
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.frobenius_exists_with_place
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.v_asIdeal_eq_span
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.unitsOfAdicCompletion_mul_mem_integralAdeles_iff
#print axioms VasiuICM.TauCetiBridge.FrobeniusPlace.rayClass_idele_decomposition
#print axioms VasiuICM.TauCetiBridge.FrobeniusExists.frobenius_exists
#print axioms VasiuICM.TauCetiBridge.ChebotarevFrob.card_eq_and_isArithFrobAt
#print axioms VasiuICM.TauCetiBridge.ChebotarevFrob.exists_isArithFrobAt
#print axioms VasiuICM.TauCetiBridge.ChebotarevFrob.isUnramified_adicCompletion_of_rat
#print axioms VasiuICM.TauCetiBridge.FrobeniusPremises.degree_scalarIsogeny
#print axioms VasiuICM.TauCetiBridge.FrobeniusPremises.mul_degree_mem
#print axioms VasiuICM.TauCetiBridge.FrobeniusPremises.eq_zero_of_diffCoeff_eq_zero
#print axioms VasiuICM.TauCetiBridge.FrobeniusPremises.algebraMap_diffCoeff
#print axioms VasiuICM.TauCetiBridge.FrobeniusPremises.quadratic_of_map
#print axioms VasiuICM.TauCetiBridge.FrobeniusPremises.frobenius_level'
#print axioms VasiuICM.TauCetiBridge.FrobeniusLevel.frobenius_level
#print axioms VasiuICM.TauCetiBridge.RayClass.restrictNormalHom_eq_inv_ideleClassArtinMap
#print axioms VasiuICM.TauCetiBridge.RayClass.rayClassQuotient_eq_inv_idealClass
#print axioms VasiuICM.TauCetiBridge.RayClass.mul_ofAdicCompletion_mem_raySubgroup
#print axioms VasiuICM.TauCetiBridge.RatAdeles.finiteAdeleExtension_int_ratInt_bijective
#print axioms VasiuICM.TauCetiBridge.RatAdeles.finiteAdeleTensorHom_bijective

-- PaperLib-backed CM conjugate lattice bridge (explicit anti-leakage gate)
#print axioms VasiuICM.TauCetiBridge.CMConjugate.exists_multiplier
#print axioms VasiuICM.TauCetiBridge.CMConjugate.multiplier_quadratic
#print axioms VasiuICM.TauCetiBridge.CMConjugate.exists_ratio
#print axioms VasiuICM.TauCetiBridge.CMConjugate.exists_mul_subset
#print axioms VasiuICM.TauCetiBridge.CMConjugate.exists_map_eq
#print axioms VasiuICM.TauCetiBridge.CMConjugate.multiplier_of_eq
#print axioms VasiuICM.TauCetiBridge.CMConjugate.im_ne_zero_of_quadratic
#print axioms VasiuICM.TauCetiBridge.CMConjugate.exists_mul_subset_of_map_eq

-- Remaining CM descent & sigma-transfer bridges
#print axioms VasiuICM.TauCetiBridge.AnalyticCM.exists_finset_descent_scalarIsogeny
#print axioms VasiuICM.TauCetiBridge.AnalyticCM.exists_finset_descent_scalarIsogeny₂
#print axioms VasiuICM.TauCetiBridge.LevelConstant.exists_mem_iInter_of_antitone
#print axioms VasiuICM.TauCetiBridge.LevelConstant.exists_forall_level
#print axioms VasiuICM.TauCetiBridge.ScalarDiffCoeff.pullbackDifferential_scalarIsogeny
#print axioms VasiuICM.TauCetiBridge.SigmaComplex.mulMap_sC_eq
#print axioms VasiuICM.TauCetiBridge.SigmaGlobal.exists_mu_sigma_eq_global
#print axioms VasiuICM.TauCetiBridge.SigmaTransfer.complex_identity
#print axioms VasiuICM.TauCetiBridge.DecompositionFrob.σbar_σw_eq_pow
#print axioms VasiuICM.TauCetiBridge.LatticePrime.lattice_eq_inv_prime
#print axioms VasiuICM.TauCetiBridge.AnalyticSigma.sigma_eq_of_mu
#print axioms VasiuICM.TauCetiBridge.TorsionPoints.exists_point_mapAlong

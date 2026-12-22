import RequestProject.Vasiu.OriginalPrescribedStageMatrixCompatibility
import RequestProject.Vasiu.OriginalPrescribedStageMatrixAlgebra
import RequestProject.Vasiu.OriginalStageScalarPaddedInput
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact classifier and both section readbacks for the ACTUAL original
transition followed by an arbitrary compatible source matrix. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R]
variable {l j : UnitDrinfeldLevel R} (hlj : l≤j) (hthree : 3∣l.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R l) (H : OriginalPrescribedDrinfeldAlgebra R j)
local instance scalarPaddedMatrixPrefixInputGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance scalarPaddedMatrixPrefixInputGroundH : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod l.val))
variable (PJ : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
variable (hP : Matrix.GeneralLinearGroup.map (ZMod.castHom hlj (ZMod l.val)) PJ=P)
variable (b : ℕ) (hj : j.val=l.val*(b*b))
local notation "MJ" => originalStageMatrixMarkedFamily R H (hthree.trans hlj) PJ
local notation "UJ" => originalStageMatrixFirst R H PJ
local notation "VJ" => originalStageMatrixSecond R H PJ
local notation "GJ" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family MJ)
local notation "U0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) UJ
local notation "V0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) VJ

def originalScalarPaddedMatrixPrefixAlgebra : D.carrier →ₐ[R] H.carrier :=
  (originalCyclicOutgoingGroundTransition R hlj hthree D H).comp
    (originalStageMatrixAlgebra R D hthree P)
local notation "beta" => originalScalarPaddedMatrixPrefixAlgebra R hlj hthree D H P

include hP in
theorem originalScalarPaddedMatrixPrefixAlgebra_spec :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta)) =
      originalStageMatrixMap R H (hthree.trans hlj) PJ ≫ originalPrescribedDrinfeldTransitionMap R hlj hthree D H := by
  rw [originalScalarPaddedMatrixPrefixAlgebra,nativeAlgHomSpec_comp,
    originalCyclicOutgoingGroundTransition_spec,originalStageMatrixAlgebra_spec]
  exact (originalStageMatrixMap_transition R hlj hthree D H P PJ hP).symm

include hP in
theorem originalScalarPaddedMatrixPrefix_coefficient :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta)) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R MJ).toRingHom) := by
  rw [originalScalarPaddedMatrixPrefixAlgebra_spec R hlj hthree D H P PJ hP,
    Category.assoc,originalPrescribedDrinfeldTransitionMap_over]
  exact (originalStageMatrixMap_spec R H (hthree.trans hlj) PJ).1

include hP hj in
theorem originalScalarPaddedMatrixPrefix_first :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta)) ≫ D.first.val =
      (OriginalMarkedFamily.classifierProjectedSection R MJ U0).val := by
  rw [originalScalarPaddedMatrixPrefixAlgebra_spec R hlj hthree D H P PJ hP,
    Category.assoc,originalPrescribedDrinfeldTransitionMap_first,
    originalStageScalarPadded_ratio R b hj]
  rw [CommGroupSchemeOver.native_nsmul_val,←Category.assoc,
    (originalStageMatrixMap_spec R H (hthree.trans hlj) PJ).2.1]
  rw [classifierProjected_nsmul,CommGroupSchemeOver.native_nsmul_val]

include hP hj in
theorem originalScalarPaddedMatrixPrefix_second :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta)) ≫ D.second.val =
      (OriginalMarkedFamily.classifierProjectedSection R MJ V0).val := by
  rw [originalScalarPaddedMatrixPrefixAlgebra_spec R hlj hthree D H P PJ hP,
    Category.assoc,originalPrescribedDrinfeldTransitionMap_second,
    originalStageScalarPadded_ratio R b hj]
  rw [CommGroupSchemeOver.native_nsmul_val,←Category.assoc,
    (originalStageMatrixMap_spec R H (hthree.trans hlj) PJ).2.2]
  rw [classifierProjected_nsmul,CommGroupSchemeOver.native_nsmul_val]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefix_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefix_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefix_second

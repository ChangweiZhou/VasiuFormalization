import RequestProject.Vasiu.OriginalCoefficientStageGroundAlgebra
import RequestProject.Vasiu.OriginalCoefficientFamilyMatrixHigher
import RequestProject.Vasiu.OriginalMarkedCrossGroundBaseChange
import RequestProject.Vasiu.OriginalPrescribedCoefficientTransitionNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual ground-change square for the original finite matrix maps.
The coefficient classifier is allowed to change on both sides. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AbelianSchemeCore StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val) (hR : 3 ∣ i.val) (hS : 3 ∣ j.val)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
  (hBA : Matrix.GeneralLinearGroup.map
    (ZMod.castHom (dvd_of_eq hn) (ZMod i.val)) B = A)
local instance originalCoefficientMatrixSquareInstance1 : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalCoefficientMatrixSquareInstance2 : Algebra S E.carrier := outgoingSourceGroundAlgebra S E
local instance originalCoefficientMatrixSquareInstance3 : Algebra R E.carrier := originalCoefficientStageRestrictedGround R S E
local instance originalCoefficientMatrixSquareInstance4 : IsScalarTower R S E.carrier := IsScalarTower.of_algebraMap_eq' rfl
local notation "MR" => originalStageMatrixMarkedFamily R D hR A
local notation "MS" => originalStageMatrixMarkedFamily S E hS B
local notation "phi" => originalPrescribedCoefficientStageGroundAlgHom R S D E hn
local notation "t" => originalPrescribedCoefficientStageMap R S D E hn
local notation "e" => originalCoefficientFamilyIso R S D E hn

include hBA in
theorem originalCoefficientStageMatrix_modThree :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hS (ZMod 3)) B =
      Matrix.GeneralLinearGroup.map (ZMod.castHom hR (ZMod 3)) A := by
  calc
    _ = Matrix.GeneralLinearGroup.map (ZMod.castHom hR (ZMod 3))
      (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_of_eq hn) (ZMod i.val)) B) :=
      (generalLinearResidueMap_comp hR (dvd_of_eq hn) hS B).symm
    _ = _ := congrArg (Matrix.GeneralLinearGroup.map (ZMod.castHom hR (ZMod 3))) hBA

include hBA in
theorem originalPrescribedCoefficientStageMap_matrix :
    t ≫ originalStageMatrixMap R D hR A =
      originalStageMatrixMap S E hS B ≫ t := by
  have he : OriginalMarkedCarrierComparison (MS).family ((MR).baseChange (phi).toRingHom).family
      (MS).first (MS).second ((MR).baseChange (phi).toRingHom).first
      ((MR).baseChange (phi).toRingHom).second e :=
    originalCoefficientFamilyIso_matrix_marked R S D E hn
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hR (ZMod 3)) A)
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hS (ZMod 3)) B)
      (originalCoefficientStageMatrix_modThree R S hn hR hS A B hBA)
  have hc := classifierSpec_crossGround_baseChange R S (MR) (MS) phi e he
  have hP := classifierProjectedSection_crossGround_baseChange R S (MR) (MS) phi e he
    (originalStageMatrixFirst R D A) (originalStageMatrixFirst S E B)
    (originalCoefficientFamilyIso_matrixFirst R S D E hn A B hBA)
  have hQ := classifierProjectedSection_crossGround_baseChange R S (MR) (MS) phi e he
    (originalStageMatrixSecond R D A) (originalStageMatrixSecond S E B)
    (originalCoefficientFamilyIso_matrixSecond R S D E hn A B hBA)
  have ht : Spec.map (CommRingCat.ofHom (phi).toRingHom) = t :=
    originalPrescribedCoefficientStageRingHom_spec R S D E hn
  rw [ht] at hc hP hQ
  have hcoeff := originalPrescribedCoefficientStageMap_spec R S D E hn
  have hr := originalStageMatrixMap_spec R D hR A
  have hs := originalStageMatrixMap_spec S E hS B
  apply originalPrescribed_points_ext_over R D E.carrier
    (t ≫ Spec.map (CommRingCat.ofHom (classifierAlgHom R (MR)).toRingHom))
  · rw [Category.assoc,hr.1]
  · rw [Category.assoc,hcoeff.1,← Category.assoc,hs.1]
    exact hc
  · rw [Category.assoc,hr.2.1,Category.assoc,hcoeff.2.1,← Category.assoc,hs.2.1]
    exact hP.symm
  · rw [Category.assoc,hr.2.2,Category.assoc,hcoeff.2.2,← Category.assoc,hs.2.2]
    exact hQ.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientStageMatrix_modThree
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientStageMap_matrix

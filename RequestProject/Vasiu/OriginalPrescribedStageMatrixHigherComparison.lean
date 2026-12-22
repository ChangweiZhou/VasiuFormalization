import RequestProject.Vasiu.OriginalPrescribedStageMatrixMarkedComparison
import RequestProject.Vasiu.OriginalPrescribedStageMatrixCartesianTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Higher matrix transition through the SAME existing Cartesian family
comparison. The needed projection equation is produced from actual original
section naturality, not supplied as a new assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))

theorem originalStageMatrixTransitionIso_higherFirst
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageMatrixFirst R E B)).val ≫
        (originalStageFamilyBaseChangeIso R hij hthree D E).hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom))
        (originalStageMatrixFirst R D A)).val :=
  originalStageFamilyBaseChangeIso_section R (i := i) (j := j) hij hthree D E
    (originalStageMatrixFirst R D A)
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageMatrixFirst R E B))
    (originalStageMatrixTransition_projectionFirst R hij hthree D E A B hAB)

#print axioms originalStageMatrixTransitionIso_higherFirst

theorem originalStageMatrixTransitionIso_higherSecond
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageMatrixSecond R E B)).val ≫
        (originalStageFamilyBaseChangeIso R hij hthree D E).hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom))
        (originalStageMatrixSecond R D A)).val :=
  originalStageFamilyBaseChangeIso_section R (i := i) (j := j) hij hthree D E
    (originalStageMatrixSecond R D A)
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageMatrixSecond R E B))
    (originalStageMatrixTransition_projectionSecond R hij hthree D E A B hAB)

#print axioms originalStageMatrixTransitionIso_higherSecond

end VasiuICM.StandardModularUniversalProjectiveCurve

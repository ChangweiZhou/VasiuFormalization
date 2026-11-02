import RequestProject.Vasiu.ActualLocalizedTripleLegs
import RequestProject.Vasiu.ActualLocalizedSwapEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleEquiv_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleEquiv_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

/-- Contravariant orientation: the Spec iso goes from abc to bca. -/
def actualLocalizedStageCycleEquiv (j : Under i) : (actualLocalizedStageRing R i ((t*u)*s) j) ≃ₐ[actualStageRing R j.right] (actualLocalizedStageRing R i ((s*t)*u) j) := by
  have he : (t*u)*s = (s*t)*u := by ac_rfl
  letI : IsLocalization.Away
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((t*u)*s)) (actualLocalizedStageRing R i ((s*t)*u) j) := by
    rw [he]
    infer_instance
  exact IsLocalization.algEquiv
    (Submonoid.powers (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((t*u)*s))) _ _

theorem actualLocalizedStageCycleEquiv_numerator (j : Under i) (x : actualStageRing R j.right) :
    actualLocalizedStageCycleEquiv R i s t u j (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedStageCycleEquiv R i s t u j).commutes x

/-- Contravariant orientation: the Spec iso goes from abc to bca. -/
def actualLocalizedFullCycleEquiv : (actualLocalizedFullRing R i ((t*u)*s)) ≃ₐ[originalPrescribedDrinfeldLimitRing R] (actualLocalizedFullRing R i ((s*t)*u)) := by
  have he : (t*u)*s = (s*t)*u := by ac_rfl
  letI : IsLocalization.Away
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) ((t*u)*s)) (actualLocalizedFullRing R i ((s*t)*u)) := by
    rw [he]
    infer_instance
  exact IsLocalization.algEquiv
    (Submonoid.powers (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) ((t*u)*s))) _ _

theorem actualLocalizedFullCycleEquiv_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullCycleEquiv R i s t u (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedFullCycleEquiv R i s t u).commutes x

end VasiuICM.StandardModularUniversalProjectiveCurve

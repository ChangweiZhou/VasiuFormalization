import RequestProject.Vasiu.ActualLocalizedTripleLegs

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedTripleDuplicateAway_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i) (j : Under i)

/-- No replacement ring: the literal triple ring also inverts the duplicated product. -/
theorem actualLocalizedStageTriple_duplicate_away :
    IsLocalization.Away
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t) *
       algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*u))
      (actualLocalizedStageRing R i ((s*t)*u) j) := by
  let f := algebraMap (actualStageRing R i) (actualStageRing R j.right)
  have hd : f s ∣ f ((s*t)*u) := map_dvd f ⟨t*u, by simp only [mul_assoc]⟩
  have hu : IsUnit (algebraMap (actualStageRing R j.right)
      (actualLocalizedStageRing R i ((s*t)*u) j) (f s)) :=
    IsLocalization.Away.isUnit_of_dvd (S := actualLocalizedStageRing R i ((s*t)*u) j)
      (f ((s*t)*u)) hd
  have he : f ((s*t)*u) * f s = f (s*t) * f (s*u) := by
    simp only [map_mul]
    ac_rfl
  change IsLocalization.Away (f (s*t) * f (s*u)) _
  rw [← he]
  exact IsLocalization.Away.mul_of_isUnit (f ((s*t)*u)) (f s) hu

end VasiuICM.StandardModularUniversalProjectiveCurve

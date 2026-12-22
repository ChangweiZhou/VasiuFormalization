import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal torsion of lowered original intrinsic generators, derived by
power arithmetic from the actual full higher basis. No finite-etale lowering
or extra lower-basis hypothesis is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (E : OriginalPrescribedDrinfeldAlgebra R j) (hij : i ≤ j)

include hij in
theorem originalStageIntrinsic_lower_torsion :
    (schemeHomOverToOverHom
      ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (j.val/i.val) (originalStageIntrinsicFirst R E)))^i.val = 1 ∧
    (schemeHomOverToOverHom
      ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (j.val/i.val) (originalStageIntrinsicSecond R E)))^i.val = 1 := by
  let G := (originalStageMarkedFamily R E).family.toCommGroupSchemeOver
  have ht := (originalStageIntrinsic_basis R E).generators_pow_eq_one G (𝟙 _) j.two_le
  constructor
  · rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.div_mul_cancel hij]
    exact ht.1
  · rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.div_mul_cancel hij]
    exact ht.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsic_lower_torsion

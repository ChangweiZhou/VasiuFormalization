import RequestProject.Vasiu.OriginalPrescribedStageIntrinsicLowerTorsion

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Torsion of the lowered ORIGINAL universal-family sections themselves.
This uses their actual full basis, without changing the test scheme or family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (E : OriginalPrescribedDrinfeldAlgebra R j) (hij : i ≤ j)

include hij in
theorem originalStageRawGenerator_lower_torsion :
    (schemeHomOverToOverHom
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        E.baseMap (j.val/i.val) E.first))^i.val = 1 ∧
    (schemeHomOverToOverHom
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        E.baseMap (j.val/i.val) E.second))^i.val = 1 := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  have ht := E.basis.generators_pow_eq_one G E.baseMap j.two_le
  constructor
  · rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.div_mul_cancel hij]
    exact ht.1
  · rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.div_mul_cancel hij]
    exact ht.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageRawGenerator_lower_torsion

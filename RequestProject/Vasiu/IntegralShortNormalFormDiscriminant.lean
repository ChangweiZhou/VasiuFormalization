import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-! Integral short normalization does not rescale the discriminant. This is
an integral coefficient-ring change, not a fraction-field change whose
integrality has to be assumed. No minimality or reduction theorem is asserted. -/
namespace VasiuICM
open WeierstrassCurve
variable {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]

theorem integralShortNormalForm_u (W : WeierstrassCurve R) : W.toShortNF.u = 1 := by
  simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]

theorem integralShortNormalForm_discriminant (W : WeierstrassCurve R) :
    (W.toShortNF • W).Δ = W.Δ := by
  rw [variableChange_Δ, integralShortNormalForm_u]
  simp

theorem exists_integralShortNormalForm_preserving_discriminant
    (W : WeierstrassCurve R) :
    ∃ C : VariableChange R, C.u = 1 ∧ (C • W).IsShortNF ∧ (C • W).Δ = W.Δ :=
  ⟨W.toShortNF, integralShortNormalForm_u W, inferInstance,
    integralShortNormalForm_discriminant W⟩

end VasiuICM
#print axioms VasiuICM.integralShortNormalForm_discriminant
#print axioms VasiuICM.exists_integralShortNormalForm_preserving_discriminant

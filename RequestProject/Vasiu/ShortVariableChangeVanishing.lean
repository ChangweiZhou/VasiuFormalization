import RequestProject.Vasiu.PeriodLatticeRigidity

/-! Exposes the actual translation/shear vanishing proved internally in
PeriodLatticeRigidity.variableChange_short. No choice of a new variable change.
-/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.PeriodLatticeVariableChangeWitness

 theorem variableChange_short_coefficients_vanish
    (C : WeierstrassCurve.VariableChange ℂ) (a₄ a₆ b₄ b₆ : ℂ)
    (h : C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ) =
      ⟨0, 0, 0, b₄, b₆⟩) : C.s = 0 ∧ C.r = 0 ∧ C.t = 0 := by
  have hu : ((C.u⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₁ = 0 := by rw [h]
  have h2 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₂ = 0 := by rw [h]
  have h3 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₃ = 0 := by rw [h]
  rw [WeierstrassCurve.variableChange_a₁] at h1
  rw [WeierstrassCurve.variableChange_a₂] at h2
  rw [WeierstrassCurve.variableChange_a₃] at h3
  simp only at h1 h2 h3
  have hu2 : ((C.u⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : ((C.u⁻¹ : ℂˣ) : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ hu
  have hs0 : C.s = 0 := by
    rcases mul_eq_zero.mp h1 with hx | hx
    · exact absurd hx hu
    · linear_combination hx / 2
  have hr0 : C.r = 0 := by
    rcases mul_eq_zero.mp h2 with hx | hx
    · exact absurd hx hu2
    · rw [hs0] at hx
      linear_combination hx / 3
  have ht0 : C.t = 0 := by
    rcases mul_eq_zero.mp h3 with hx | hx
    · exact absurd hx hu3
    · rw [hr0] at hx
      linear_combination hx / 2
  exact ⟨hs0, hr0, ht0⟩

#print axioms variableChange_short_coefficients_vanish
end VasiuICM.PeriodLatticeVariableChangeWitness

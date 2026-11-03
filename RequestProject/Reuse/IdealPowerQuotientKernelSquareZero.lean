import RequestProject.Reuse.IdealPowerQuotientStepKernel

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (m : Ideal A)

theorem idealPowerQuotientStep_kernel_squareZero (n : ℕ) (hn : 1≤n) :
    (RingHom.ker (idealPowerQuotientStep A m n))^2 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  exact Ideal.mem_bot.mpr (idealPowerQuotientStep_kernel_mul_zero A m n hn ⟨x,hx⟩ ⟨y,hy⟩)
end VasiuICM

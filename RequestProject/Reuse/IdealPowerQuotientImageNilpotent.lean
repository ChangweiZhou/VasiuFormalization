import RequestProject.Reuse.IdealPowerQuotientStepKernel

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (m : Ideal A)

theorem idealPowerQuotient_image_pow_zero (n : ℕ) :
    (Ideal.map (Ideal.Quotient.mk (m^n)) m)^n = ⊥ := by
  rw [← Ideal.map_pow,Ideal.map_quotient_self]

theorem idealPowerQuotientStep_kernel_le_image (n : ℕ) (hn : 1 ≤ n) :
    RingHom.ker (idealPowerQuotientStep A m n) ≤
      Ideal.map (Ideal.Quotient.mk (m^(n+1))) m := by
  rw [idealPowerQuotientStep_kernel]
  exact Ideal.map_mono (Ideal.pow_le_self (Nat.ne_of_gt hn))
end VasiuICM

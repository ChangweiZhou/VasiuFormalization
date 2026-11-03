import RequestProject.Reuse.WittTargetMaximalQuotientStep
import RequestProject.Reuse.IdealPowerQuotientImageNilpotent
import RequestProject.Reuse.WittRelativeMapKernel

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance targetRestrictedKernelLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittTargetMaximalStep_restricted_kernel_iff (n : ℕ) (hn : 1 ≤ n)
    (w : WittVector p (Q ⧸ m^(n+1))) :
    (w ∈ RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n)) ∧
      w ∈ wittRestrictedIdeal p (Q ⧸ m^(n+1)) (Ideal.map (Ideal.Quotient.mk (m^(n+1)) : Q →+* (Q ⧸ m^(n+1))) m)) ↔
    (∀ j, w.coeff j ∈ RingHom.ker (wittTargetMaximalQuotientStep p k n)) ∧
      (∃ M : ℕ, ∀ j ≥ M, w.coeff j = 0) := by
  exact wittRelativeMapKernel_restricted_iff p (Q ⧸ m^(n+1)) (Q ⧸ m^n)
    (wittTargetMaximalQuotientStep p k n) (Ideal.map (Ideal.Quotient.mk (m^(n+1)) : Q →+* (Q ⧸ m^(n+1))) m)
    (n+1) (idealPowerQuotient_image_pow_zero Q m (n+1))
    (idealPowerQuotientStep_kernel_le_image Q m n hn) w
end VasiuICM

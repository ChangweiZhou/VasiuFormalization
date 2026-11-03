import RequestProject.Reuse.WittTargetRelativeKernelDividedFrobenius
import RequestProject.Reuse.WittRelativeKernelRestrictedShift
import RequestProject.Reuse.IdealPowerQuotientImageNilpotent

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance relativeRestrictedShiftLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "A" n => Q ⧸ m^(n+1)
local notation "B" n => Q ⧸ m^n
local notation "J" n => Ideal.map (Ideal.Quotient.mk (m^(n+1)) : Q →+* (A n)) m
local notation "K" n => RingHom.ker
  (WittVector.map (wittTargetMaximalQuotientStep p k n) : WittVector p (A n) →+* WittVector p (B n))

theorem wittTargetRelativeKernelDividedFrobenius_restricted (n : ℕ) (hn : 1≤n)
    (z : K n) (hz : (z : WittVector p (A n)) ∈ wittRestrictedIdeal p (A n) (J n)) :
    (wittTargetRelativeKernelDividedFrobenius p k n hn z : WittVector p (A n)) ∈
      wittRestrictedIdeal p (A n) (J n) :=
  wittRelativeKernelDividedFrobenius_restricted p (A n) (B n)
    (wittTargetMaximalQuotientStep p k n) (idealPowerQuotientStep_kernel_squareZero Q m n hn)
    (J n) (n+1) (idealPowerQuotient_image_pow_zero Q m (n+1))
    (idealPowerQuotientStep_kernel_le_image Q m n hn) z hz

theorem wittTargetRelativeKernelDividedFrobenius_locally_nilpotent (n : ℕ) (hn : 1≤n)
    (z : K n) (hz : (z : WittVector p (A n)) ∈ wittRestrictedIdeal p (A n) (J n)) :
    ∃ r : ℕ, ((wittTargetRelativeKernelDividedFrobenius p k n hn)^[r]) z = 0 :=
  wittRelativeKernelDividedFrobenius_restricted_nilpotent p (A n) (B n)
    (wittTargetMaximalQuotientStep p k n) (idealPowerQuotientStep_kernel_squareZero Q m n hn)
    (J n) (n+1) (idealPowerQuotient_image_pow_zero Q m (n+1)) z hz
end VasiuICM

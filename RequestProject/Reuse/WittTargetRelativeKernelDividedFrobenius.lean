import RequestProject.Reuse.WittRelativeKernelDividedFrobenius
import RequestProject.Reuse.IdealPowerQuotientKernelSquareZero
import RequestProject.Reuse.WittTargetMaximalQuotientStep

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance relativeTargetShiftLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "A" n => Q ⧸ m^(n+1)
local notation "B" n => Q ⧸ m^n
local notation "K" n => RingHom.ker
  (WittVector.map (wittTargetMaximalQuotientStep p k n) : WittVector p (A n) →+* WittVector p (B n))

def wittTargetRelativeKernelDividedFrobenius (n : ℕ) (hn : 1≤n) :
    (K n) →ₛₗ[WittVector.frobenius (p := p) (R := A n)] (K n) :=
  wittRelativeKernelDividedFrobenius p (A n) (B n) (wittTargetMaximalQuotientStep p k n)
    (idealPowerQuotientStep_kernel_squareZero Q m n hn)

theorem wittTargetRelativeKernelDividedFrobenius_coeff (n : ℕ) (hn : 1≤n)
    (z : K n) (i : ℕ) :
    (wittTargetRelativeKernelDividedFrobenius p k n hn z : WittVector p (A n)).coeff i =
      (z : WittVector p (A n)).coeff (i+1) := rfl
end VasiuICM

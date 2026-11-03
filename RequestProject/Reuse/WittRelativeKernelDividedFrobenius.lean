import RequestProject.Reuse.WittRelativeKernelQuotientEquiv
import RequestProject.Reuse.WittSquareZeroKernelTailSemilinear

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
local notation "K" => RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B)

def wittRelativeKernelDividedFrobenius (hJ : (RingHom.ker f)^2=⊥) :
    K →ₛₗ[WittVector.frobenius (p := p) (R := A)] K :=
  (wittRelativeKernelQuotientEquiv p A B f).symm.toLinearMap.comp
    ((wittSquareZeroKernelDividedFrobenius p A (RingHom.ker f) hJ).comp
      (wittRelativeKernelQuotientEquiv p A B f).toLinearMap)

theorem wittRelativeKernelDividedFrobenius_coeff (hJ : (RingHom.ker f)^2=⊥)
    (z : K) (n : ℕ) :
    (wittRelativeKernelDividedFrobenius p A B f hJ z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := rfl
end VasiuICM

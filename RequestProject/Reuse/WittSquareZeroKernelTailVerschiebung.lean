import RequestProject.Reuse.WittSquareZeroKernelTail
import RequestProject.Reuse.WittKernelDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
local notation "K" J => RingHom.ker (WittVector.map (Ideal.Quotient.mk J) :
  WittVector p A →+* WittVector p (A ⧸ J))

theorem wittSquareZeroKernelTail_eq_inverseV (J : Ideal A) (z : K J)
    (h0 : (z : WittVector p A).coeff 0 = 0) :
    (wittSquareZeroKernelTail p A J z : WittVector p A) =
      wittKernelDividedFrobenius p A ⟨z,h0⟩ := rfl

theorem wittSquareZeroKernelTail_verschiebung (J : Ideal A) (z : K J)
    (h0 : (z : WittVector p A).coeff 0 = 0) :
    WittVector.verschiebung (wittSquareZeroKernelTail p A J z : WittVector p A) = z := by
  rw [wittSquareZeroKernelTail_eq_inverseV p A J z h0]
  exact wittKernelDividedFrobenius_verschiebung p A ⟨z,h0⟩
end VasiuICM

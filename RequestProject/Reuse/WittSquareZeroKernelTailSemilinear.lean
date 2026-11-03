import RequestProject.Reuse.WittSquareZeroKernelTail
import RequestProject.Reuse.WittSquareZeroMultiplicationCoefficients
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
local notation "K" J => RingHom.ker (WittVector.map (Ideal.Quotient.mk J) :
  WittVector p A →+* WittVector p (A ⧸ J))

theorem wittSquareZeroKernelTail_smul (J : Ideal A) (hJ : J^2=⊥)
    (a : WittVector p A) (z : K J) :
    wittSquareZeroKernelTail p A J (a • z) =
      WittVector.frobenius a • wittSquareZeroKernelTail p A J z := by
  apply Subtype.ext
  apply WittVector.ext
  intro n
  change (a * (z : WittVector p A)).coeff (n+1) =
    (WittVector.frobenius a * (wittSquareZeroKernelTail p A J z : WittVector p A)).coeff n
  rw [mul_comm a, wittSquareZero_mul_coeff p A J hJ _ _ (wittIdealKernel_coeff p A J z),
    mul_comm (WittVector.frobenius a),
    wittSquareZero_mul_coeff p A J hJ _ _
      (wittIdealKernel_coeff p A J (wittSquareZeroKernelTail p A J z)),
    wittSquareZeroKernelTail_coeff]
  have hg := WittVector.ghostComponent_frobenius (p := p) n a
  simp only [WittVector.ghostComponent_apply,aeval_wittPolynomial] at hg
  rw [hg]

def wittSquareZeroKernelDividedFrobenius (J : Ideal A) (hJ : J^2=⊥) :
    (K J) →ₛₗ[WittVector.frobenius (p := p) (R := A)] (K J) where
  toFun := wittSquareZeroKernelTail p A J
  map_add' := wittSquareZeroKernelTail_add p A J hJ
  map_smul' := wittSquareZeroKernelTail_smul p A J hJ

theorem wittSquareZeroKernelDividedFrobenius_coeff (J : Ideal A) (hJ : J^2=⊥)
    (z : K J) (n : ℕ) :
    (wittSquareZeroKernelDividedFrobenius p A J hJ z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := rfl
end VasiuICM

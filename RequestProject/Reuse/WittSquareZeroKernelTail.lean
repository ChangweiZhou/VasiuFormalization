import RequestProject.Reuse.WittAdditionSquareZeroCoefficients
import RequestProject.Reuse.WittRestrictedAdditionClosure

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
local notation "K" J => RingHom.ker (WittVector.map (Ideal.Quotient.mk J) :
  WittVector p A →+* WittVector p (A ⧸ J))

theorem wittIdealKernel_coeff (J : Ideal A) (z : K J) (n : ℕ) :
    (z : WittVector p A).coeff n ∈ J :=
  (wittCoefficients_mem_ideal_iff p A J z).mpr z.property n

def wittSquareZeroKernelTail (J : Ideal A) (z : K J) : K J :=
  ⟨WittVector.mk p (fun n => (z : WittVector p A).coeff (n+1)),
    (wittCoefficients_mem_ideal_iff p A J _).mp (fun n => wittIdealKernel_coeff p A J z (n+1))⟩

theorem wittSquareZeroKernelTail_coeff (J : Ideal A) (z : K J) (n : ℕ) :
    (wittSquareZeroKernelTail p A J z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := rfl

theorem wittSquareZeroKernelTail_add (J : Ideal A) (hJ : J^2=⊥) (z w : K J) :
    wittSquareZeroKernelTail p A J (z+w) =
      wittSquareZeroKernelTail p A J z + wittSquareZeroKernelTail p A J w := by
  apply Subtype.ext
  apply WittVector.ext
  intro n
  change ((z : WittVector p A)+(w : WittVector p A)).coeff (n+1) =
    ((wittSquareZeroKernelTail p A J z : WittVector p A)+
      (wittSquareZeroKernelTail p A J w : WittVector p A)).coeff n
  rw [wittAddition_squareZero_coeff p A J hJ _ _ (wittIdealKernel_coeff p A J z)
    (wittIdealKernel_coeff p A J w),
    wittAddition_squareZero_coeff p A J hJ _ _
      (wittIdealKernel_coeff p A J (wittSquareZeroKernelTail p A J z))
      (wittIdealKernel_coeff p A J (wittSquareZeroKernelTail p A J w))]
  rfl
end VasiuICM

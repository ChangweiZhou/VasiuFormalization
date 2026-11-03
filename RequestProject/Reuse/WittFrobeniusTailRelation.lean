import RequestProject.Reuse.WittTeichmullerShiftDecomposition
import Mathlib.RingTheory.WittVector.Identities

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittFrobenius_eq_prime_mul_shift (w : WittVector p A)
    (h : WittVector.frobenius (WittVector.teichmuller p (w.coeff 0)) = 0) :
    WittVector.frobenius w = (p : WittVector p A) * w.shift 1 := by
  have he := congrArg (WittVector.frobenius (p:=p) (R:=A))
    (wittTeichmuller_shift_decomposition p A w)
  rw [map_add,h,zero_add,WittVector.frobenius_verschiebung] at he
  exact he.symm.trans (mul_comm _ _)
end VasiuICM

import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.Regular.Basic

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittGhost_injective_of_regular (hp : IsRegular (p : A)) :
    Function.Injective (WittVector.ghostMap (p := p) (R := A)) := by
  intro x y h
  apply WittVector.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrFun h n
    change WittVector.ghostComponent n x = WittVector.ghostComponent n y at hn
    simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hn
    have hs : (∑ i ∈ Finset.range n, (p : A)^i * x.coeff i ^ (p^(n-i))) =
        ∑ i ∈ Finset.range n, (p : A)^i * y.coeff i ^ (p^(n-i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]
    rw [hs] at hn
    exact (hp.pow n).left (add_left_cancel hn)

end VasiuICM

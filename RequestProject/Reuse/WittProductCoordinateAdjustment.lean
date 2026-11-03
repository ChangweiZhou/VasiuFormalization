import RequestProject.Reuse.WittGhostPrefixReadbacks
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

def wittCoordinateAdjust (x : WittVector p A) (n : ℕ) (d : A) : WittVector p A :=
  WittVector.mk p (Function.update x.coeff n (x.coeff n + d))

theorem wittCoordinateAdjust_below (x : WittVector p A) (n : ℕ) (d : A) (i : ℕ) (hi : i < n) :
    (wittCoordinateAdjust p A x n d).coeff i = x.coeff i :=
  Function.update_of_ne (Nat.ne_of_lt hi) _ _

theorem wittCoordinateAdjust_at (x : WittVector p A) (n : ℕ) (d : A) :
    (wittCoordinateAdjust p A x n d).coeff n = x.coeff n + d := Function.update_self _ _ _

theorem wittCoordinateAdjust_ghost (x : WittVector p A) (n : ℕ) (d : A) :
    WittVector.ghostComponent n (wittCoordinateAdjust p A x n d) =
      WittVector.ghostComponent n x + (p : A)^n*d := by
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    Nat.sub_self, pow_zero, pow_one, wittCoordinateAdjust_at]
  have hs : (∑ i ∈ Finset.range n, (p : A)^i *
      (wittCoordinateAdjust p A x n d).coeff i ^ (p^(n-i))) =
      ∑ i ∈ Finset.range n, (p : A)^i * x.coeff i ^ (p^(n-i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [wittCoordinateAdjust_below p A x n d i (Finset.mem_range.mp hi)]
  rw [hs]
  ring

theorem wittProductCoordinateAdjustment (hp : IsRegular (p : A))
    (w x : WittVector p A) (n : ℕ) (d : A) :
    (w * wittCoordinateAdjust p A x n d).coeff n =
      (w*x).coeff n + WittVector.ghostComponent n w * d := by
  have hl : ∀ i < n, (w * wittCoordinateAdjust p A x n d).coeff i = (w*x).coeff i := by
    intro i hi
    apply wittMul_coeff_eq_of_right_prefix p A hp
    intro j hj
    exact wittCoordinateAdjust_below p A x n d j (lt_of_le_of_lt hj hi)
  have hn := (WittVector.ghostComponent (p := p) (R := A) n).map_mul w
    (wittCoordinateAdjust p A x n d)
  rw [wittCoordinateAdjust_ghost] at hn
  have ho := (WittVector.ghostComponent (p := p) (R := A) n).map_mul w x
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] at hn ho
  simp only [Nat.sub_self, pow_zero, pow_one] at hn ho
  have hs : (∑ i ∈ Finset.range n, (p : A)^i *
      (w * wittCoordinateAdjust p A x n d).coeff i ^ (p^(n-i))) =
      ∑ i ∈ Finset.range n, (p : A)^i * (w*x).coeff i ^ (p^(n-i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hl i (Finset.mem_range.mp hi)]
  rw [hs] at hn
  apply (hp.pow n).left
  linear_combination hn - ho

end VasiuICM

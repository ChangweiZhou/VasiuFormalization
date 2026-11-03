import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel

noncomputable section
namespace VasiuICM
open scoped BigOperators
variable (M : Type*) [AddCommGroup M] (U : M →+ M)

def additiveCorrection : M →+ M := AddMonoidHom.id M - U

theorem additiveCorrection_apply (x : M) : additiveCorrection M U x = x - U x := rfl

theorem additiveCorrection_partial_sum (n : ℕ) (x : M) :
    additiveCorrection M U (∑ i ∈ Finset.range n, U^[i] x) = x - U^[n] x := by
  induction n with
  | zero => simp [additiveCorrection]
  | succ n hn =>
    rw [Finset.sum_range_succ, map_add, hn, additiveCorrection_apply]
    rw [Function.iterate_succ_apply']
    abel

theorem additiveCorrection_bijective
    (hU : ∀ x : M, ∃ n : ℕ, U^[n] x = 0) :
    Function.Bijective (additiveCorrection M U) := by
  constructor
  · apply (injective_iff_map_eq_zero (additiveCorrection M U)).mpr
    intro x hx
    have hfix : U x = x := (sub_eq_zero.mp hx).symm
    have hi : ∀ n : ℕ, U^[n] x = x := by
      intro n
      induction n with
      | zero => rfl
      | succ n hn => rw [Function.iterate_succ_apply', hn, hfix]
    obtain ⟨n,hn⟩ := hU x
    exact (hi n).symm.trans hn
  · intro x
    obtain ⟨n,hn⟩ := hU x
    refine ⟨∑ i ∈ Finset.range n, U^[i] x, ?_⟩
    rw [additiveCorrection_partial_sum, hn, sub_zero]

theorem additiveCorrection_existsUnique
    (hU : ∀ x : M, ∃ n : ℕ, U^[n] x = 0) (w : M) :
    ∃! x : M, x - U x = w := by
  obtain ⟨x,hx⟩ := (additiveCorrection_bijective M U hU).surjective w
  refine ⟨x,hx,?_⟩
  intro y hy
  exact (additiveCorrection_bijective M U hU).injective (hy.trans hx.symm)

end VasiuICM

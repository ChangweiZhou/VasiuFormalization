import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Iterate

noncomputable section
namespace VasiuICM
open scoped BigOperators
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M : Type*) [AddCommGroup M] [Module A M]
  (T : M →ₛₗ[σ] M)

/-- Kernels of iterates remain submodules although the iterates have varying scalar twists. -/
def semilinearIterateKernel (r : ℕ) : Submodule A M where
  carrier := {x | T^[r] x = 0}
  zero_mem' := by
    change T^[r] 0 = 0
    induction r with
    | zero => rfl
    | succ r hr => rw [Function.iterate_succ_apply', hr, map_zero]
  add_mem' := by
    intro x y hx hy
    change T^[r] x = 0 at hx
    change T^[r] y = 0 at hy
    change T^[r] (x+y) = 0
    have hadd : ∀ r (x y : M), T^[r] (x+y) = T^[r] x + T^[r] y := by
      intro r
      induction r with
      | zero => intros; rfl
      | succ r hr =>
        intro x y
        rw [Function.iterate_succ_apply', hr, map_add,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hadd, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    have hsmul : ∀ r (a : A) (x : M), T^[r] x = 0 → T^[r] (a • x) = 0 := by
      intro r
      induction r with
      | zero => intro a x hx; change x = 0 at hx; simp [hx]
      | succ r hr =>
        intro a x hx
        rw [Function.iterate_succ_apply] at hx ⊢
        rw [map_smulₛₗ]
        exact hr (σ a) (T x) hx
    exact hsmul r a x hx

variable {ι : Type*} [Fintype ι]

/-- This is the explicit finite-coordinate feedback formula, not a window feedback producer. -/
def finiteSemilinearMatrixValue (a : ι → ι → A) (x : ι → M) : ι → M :=
  fun i => ∑ j, a i j • T (x j)

theorem finiteSemilinearMatrixValue_lowers (a : ι → ι → A) (r : ℕ)
    (x : ι → M) (hx : ∀ j, T^[r+1] (x j) = 0) :
    ∀ i, T^[r] (finiteSemilinearMatrixValue A σ M T a x i) = 0 := by
  intro i
  change finiteSemilinearMatrixValue A σ M T a x i ∈ semilinearIterateKernel A σ M T r
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  change T^[r] (T (x j)) = 0
  exact (Function.iterate_succ_apply T r (x j)).symm.trans (hx j)

theorem finiteSemilinearMatrixValue_iterate_zero (a : ι → ι → A) (r : ℕ)
    (x : ι → M) (hx : ∀ j, T^[r] (x j) = 0) :
    (finiteSemilinearMatrixValue A σ M T a)^[r] x = 0 := by
  induction r generalizing x with
  | zero => funext j; exact hx j
  | succ r hr =>
    rw [Function.iterate_succ_apply]
    exact hr _ (finiteSemilinearMatrixValue_lowers A σ M T a r x hx)

/-- The exponent depends on the input; no uniform nilpotence exponent is assumed or asserted. -/
theorem finiteSemilinearMatrixValue_locally_nilpotent (a : ι → ι → A)
    (hT : ∀ x : M, ∃ r : ℕ, T^[r] x = 0) :
    ∀ x : ι → M, ∃ r : ℕ, (finiteSemilinearMatrixValue A σ M T a)^[r] x = 0 := by
  classical
  intro x
  choose r hr using fun j => hT (x j)
  let N := Finset.univ.sup r
  have hN : ∀ j, T^[N] (x j) = 0 := by
    intro j
    have hj : r j ≤ N := Finset.le_sup (Finset.mem_univ j)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    rw [hd, Nat.add_comm (r j) d, Function.iterate_add_apply, hr j]
    exact (semilinearIterateKernel A σ M T d).zero_mem
  exact ⟨N, finiteSemilinearMatrixValue_iterate_zero A σ M T a N x hN⟩

end VasiuICM

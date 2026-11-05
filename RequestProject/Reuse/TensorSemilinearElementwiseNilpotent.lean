import Mathlib.LinearAlgebra.TensorProduct.Map
import RequestProject.Reuse.ElementwiseNilpotentCorrection

noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uJ uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (J : Type uJ) [AddCommGroup J] [Module R J]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (δ : J →ₛₗ[σ] J) (F : P →ₛₗ[σ] P)

/-- Native tensor of the coefficient and module semilinear maps. -/
def tensorSemilinearOperator : J ⊗[R] P →ₛₗ[σ] J ⊗[R] P := TensorProduct.map δ F

theorem tensorSemilinearOperator_tmul (j : J) (x : P) :
    tensorSemilinearOperator R σ J P δ F (j ⊗ₜ[R] x) = δ j ⊗ₜ[R] F x := rfl

theorem tensorSemilinearOperator_iterate_tmul (n : ℕ) (j : J) (x : P) :
    (tensorSemilinearOperator R σ J P δ F)^[n] (j ⊗ₜ[R] x) =
      δ^[n] j ⊗ₜ[R] F^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, tensorSemilinearOperator_tmul,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Elementwise coefficient nilpotence suffices: finite tensor sums choose their
own exponent. There is no common global bound and no flatness assumption. -/
theorem tensorSemilinearOperator_elementwiseNilpotent
    (hδ : ∀ j : J, ∃ n : ℕ, δ^[n] j = 0) :
    ∀ z : J ⊗[R] P, ∃ n : ℕ, (tensorSemilinearOperator R σ J P δ F)^[n] z = 0 := by
  let U := tensorSemilinearOperator R σ J P δ F
  have hz : ∀ n : ℕ, U^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have ha : ∀ (n : ℕ) (x y : J ⊗[R] P), U^[n] (x + y) = U^[n] x + U^[n] y := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', ih, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  intro z
  change ∃ n : ℕ, U^[n] z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, rfl⟩
  | tmul j x =>
    obtain ⟨n, hn⟩ := hδ j
    refine ⟨n, ?_⟩
    change (tensorSemilinearOperator R σ J P δ F)^[n] (j ⊗ₜ[R] x) = 0
    rw [tensorSemilinearOperator_iterate_tmul, hn, zero_tmul]
  | add x y hx hy =>
    obtain ⟨nx, hx⟩ := hx
    obtain ⟨ny, hy⟩ := hy
    refine ⟨nx + ny, ?_⟩
    have hx' : U^[nx + ny] x = 0 := by
      rw [Nat.add_comm, Function.iterate_add_apply, hx, hz]
    have hy' : U^[nx + ny] y = 0 := by
      rw [Function.iterate_add_apply, hy, hz]
    rw [ha, hx', hy', add_zero]

/-- The additive correction id-U is bijective for this tensor operator. -/
theorem tensorSemilinearOperator_correction_bijective
    (hδ : ∀ j : J, ∃ n : ℕ, δ^[n] j = 0) :
    Function.Bijective (additiveCorrection (J ⊗[R] P)
      (tensorSemilinearOperator R σ J P δ F).toAddMonoidHom) :=
  additiveCorrection_bijective (J ⊗[R] P)
    (tensorSemilinearOperator R σ J P δ F).toAddMonoidHom
    (tensorSemilinearOperator_elementwiseNilpotent R σ J P δ F hδ)

end VasiuICM

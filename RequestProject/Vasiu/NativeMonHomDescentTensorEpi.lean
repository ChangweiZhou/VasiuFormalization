import Mathlib.CategoryTheory.Monoidal.Mon_

/-! A native monoid morphism is reflected along a native monoid morphism
whose tensor square is epi. This is the exact cancellation used for the
produced finite étale quotient; no target group law is replaced. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u v
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M N O : C} [MonObj M] [MonObj N] [MonObj O]

theorem nativeIsMonHom_of_comp_tensor_epi (q : M ⟶ N) (f : N ⟶ O)
    [IsMonHom q] [IsMonHom (q ≫ f)] [Epi (q ⊗ₘ q)] : IsMonHom f := by
  constructor
  · rw [← IsMonHom.one_hom q,Category.assoc]
    exact IsMonHom.one_hom (q ≫ f)
  · apply (cancel_epi (q ⊗ₘ q)).mp
    calc
      (q ⊗ₘ q) ≫ (μ[N] ≫ f) = μ[M] ≫ (q ≫ f) := by
        rw [← Category.assoc,← IsMonHom.mul_hom q,Category.assoc]
      _ = ((q ≫ f) ⊗ₘ (q ≫ f)) ≫ μ[O] := IsMonHom.mul_hom (q ≫ f)
      _ = (q ⊗ₘ q) ≫ ((f ⊗ₘ f) ≫ μ[O]) := by
        rw [← tensorHom_comp_tensorHom,Category.assoc]

#print axioms nativeIsMonHom_of_comp_tensor_epi
end VasiuICM

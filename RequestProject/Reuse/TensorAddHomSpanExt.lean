import Mathlib.LinearAlgebra.TensorProduct.Basic
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uJ uP uZ
variable (R : Type uR) [CommRing R]
  (J : Type uJ) [AddCommGroup J] [Module R J]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (Z : Type uZ) [AddCommGroup Z]
  (S : Set P) (hS : Submodule.span R S = ⊤)
  (f g : J ⊗[R] P →+ Z)
  (hfg : ∀ (z : J) (s : P), s ∈ S → f (z ⊗ₜ[R] s) = g (z ⊗ₜ[R] s))

include hS hfg in
theorem tensorAddHom_ext_of_span : f = g := by
  have ht (x : P) : ∀ z : J, f (z ⊗ₜ[R] x) = g (z ⊗ₜ[R] x) := by
    have hx : x ∈ Submodule.span R S := by rw [hS]; trivial
    refine Submodule.span_induction (p := fun x _ => ∀ z : J,
      f (z ⊗ₜ[R] x) = g (z ⊗ₜ[R] x)) ?_ ?_ ?_ ?_ hx
    · intro s hs z
      exact hfg z s hs
    · intro z
      simp only [TensorProduct.tmul_zero, map_zero]
    · intro x y hx hy ihx ihy z
      simp only [TensorProduct.tmul_add, map_add, ihx z, ihy z]
    · intro a x hx ih z
      rw [← TensorProduct.smul_tmul]
      exact ih (a • z)
  apply AddMonoidHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z x => exact ht x z
  | add x y hx hy => simp only [map_add, hx, hy]

include hS hfg in
theorem tensorAddHom_ext_of_span_apply (t : J ⊗[R] P) : f t = g t := by
  exact DFunLike.congr_fun (tensorAddHom_ext_of_span R J P Z S hS f g hfg) t
end VasiuICM
set_option pp.universes true
#check @VasiuICM.tensorAddHom_ext_of_span
#print axioms VasiuICM.tensorAddHom_ext_of_span
#check @VasiuICM.tensorAddHom_ext_of_span_apply
#print axioms VasiuICM.tensorAddHom_ext_of_span_apply

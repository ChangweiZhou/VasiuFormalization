import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.LeftExact
import Mathlib.RingTheory.Flat.Basic

/-! The literal Hom/tensor comparison and its presentation naturality.
No projectivity of the finitely presented source is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FlatHomBaseChange
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (P N : Type u) [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module R N]

def homTensorMap : S ⊗[R] (P →ₗ[R] N) →ₗ[S] (P →ₗ[R] S ⊗[R] N) :=
  IsBaseChange.linearMapRightBaseChangeHom S P (TensorProduct.mk R S N 1)

@[simp] theorem homTensorMap_tmul (s : S) (f : P →ₗ[R] N) (x : P) :
    homTensorMap R S P N (s ⊗ₜ[R] f) x = s ⊗ₜ[R] f x := by
  change s • (1 ⊗ₜ[R] f x) = s ⊗ₜ[R] f x
  rw [TensorProduct.smul_tmul']
  simp

variable {P}
theorem homTensorMap_precomp {F : Type u} [AddCommGroup F] [Module R F]
    (p : F →ₗ[R] P) (x : S ⊗[R] (P →ₗ[R] N)) :
    homTensorMap R S F N ((LinearMap.lcomp R N p).lTensor S x) =
      (homTensorMap R S P N x).comp p := by
  induction x using TensorProduct.induction_on with
  | zero => simp [homTensorMap]
  | tmul s f => ext y; simp
  | add x y hx hy => simp [hx,hy,LinearMap.add_comp]

variable (P)
theorem homTensorMap_bijective_of_finite_free [Module.Free R P] [Module.Finite R P] :
    Function.Bijective (homTensorMap R S P N) := by
  exact (IsBaseChange.linearMapRightBaseChangeEquiv P
    (TensorProduct.isBaseChange (R := R) (M := N) (S := S))).bijective

end VasiuICM.FlatHomBaseChange
#print axioms VasiuICM.FlatHomBaseChange.homTensorMap_precomp
#print axioms VasiuICM.FlatHomBaseChange.homTensorMap_bijective_of_finite_free

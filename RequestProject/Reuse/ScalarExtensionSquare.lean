import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
variable [IsScalarTower R S B] [IsScalarTower R A B]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The canonical comparison across a commutative scalar-extension square.
Both sides carry the ordinary target-B action; no flatness is required. -/
def scalarExtensionSquare :
    B ⊗[S] (S ⊗[R] M) ≃ₗ[B] B ⊗[A] (A ⊗[R] M) :=
  (AlgebraTensorModule.cancelBaseChange R S B B M).trans
    (AlgebraTensorModule.cancelBaseChange R A B B M).symm

theorem scalarExtensionSquare_tmul (b : B) (s : S) (m : M) :
    scalarExtensionSquare R S A B M (b ⊗ₜ[S] (s ⊗ₜ[R] m)) =
      (algebraMap S B s * b) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] m) := by
  simp [scalarExtensionSquare, Algebra.smul_def]

theorem scalarExtensionSquare_symm_tmul (b : B) (a : A) (m : M) :
    (scalarExtensionSquare R S A B M).symm (b ⊗ₜ[A] (a ⊗ₜ[R] m)) =
      (algebraMap A B a * b) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m) := by
  simp [scalarExtensionSquare, Algebra.smul_def]

theorem scalarExtensionSquare_one_tmul (m : M) :
    scalarExtensionSquare R S A B M ((1 : B) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)) =
      (1 : B) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] m) := by
  rw [scalarExtensionSquare_tmul, map_one, one_mul]
end VasiuICM
#print axioms VasiuICM.scalarExtensionSquare
#print axioms VasiuICM.scalarExtensionSquare_tmul
#print axioms VasiuICM.scalarExtensionSquare_symm_tmul
#print axioms VasiuICM.scalarExtensionSquare_one_tmul

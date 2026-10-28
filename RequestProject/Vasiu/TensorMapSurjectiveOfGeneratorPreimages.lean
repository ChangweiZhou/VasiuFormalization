import RequestProject.Vasiu.CoefficientStageScalarMapExtension
import Mathlib.RingTheory.FiniteType

/-! A SAME scalar-linear map onto a finite-type tensor algebra is
surjective once its actual target polynomial generators have preimages. -/
noncomputable section
universe u v w z
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} {D : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing D] [CommRing B] [CommRing C]
  [Algebra R D] [Algebra R B] [Algebra R C]

theorem scalar_tensorMap_surjective_of_generator_preimages
    (n : ℕ) (q : MvPolynomial (Fin n) R →ₐ[R] C) (hq : Function.Surjective q)
    (f : D ⊗[R] B →ₐ[D] D ⊗[R] C)
    (y : Fin n → D ⊗[R] B)
    (hy : ∀ i, f (y i) = (1 : D) ⊗ₜ[R] q (MvPolynomial.X i)) :
    Function.Surjective f := by
  let g : MvPolynomial (Fin n) R →ₐ[R] D ⊗[R] B := MvPolynomial.aeval y
  have hp : (f.restrictScalars R).comp g =
      (Algebra.TensorProduct.includeRight : C →ₐ[R] D ⊗[R] C).comp q := by
    ext i
    change f (MvPolynomial.aeval y (MvPolynomial.X i)) = (1 : D) ⊗ₜ[R] q (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]
    exact hy i
  have hg (p : MvPolynomial (Fin n) R) : f (g p) = (1 : D) ⊗ₜ[R] q p :=
    DFunLike.congr_fun hp p
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero f⟩
  | tmul d c =>
    obtain ⟨p,rfl⟩ := hq c
    refine ⟨algebraMap D (D ⊗[R] B) d * g p, ?_⟩
    rw [map_mul,f.commutes,hg]
    simp [Algebra.TensorProduct.algebraMap_apply]
  | add x z hx hz =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := hz
    exact ⟨x+z,map_add f x z⟩

end VasiuICM
#print axioms VasiuICM.scalar_tensorMap_surjective_of_generator_preimages

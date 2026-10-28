import RequestProject.Vasiu.FinitePresentationScalarMapDescent

/-! Coherent extension of the SAME scalar-linear map to a larger coefficient
subalgebra, with the literal tensor comparison square. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

/-- The genuine coefficient inclusion on scalar extensions. -/
def coefficientStageMap {A D : Subalgebra R S} (hAD : A ≤ D) :
    A ⊗[R] B →ₐ[R] D ⊗[R] B :=
  Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R B)

/-- Extend an actual A-linear map coherently along A≤D. -/
def coefficientStageScalarMapExtension {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B) : D ⊗[R] C →ₐ[D] D ⊗[R] B :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((coefficientStageMap hAD).comp
      ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight))
    (fun _ _ => Commute.all _ _)

@[simp]
theorem coefficientStageScalarMapExtension_one_tmul
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B) (c : C) :
    coefficientStageScalarMapExtension hAD f (1 ⊗ₜ[R] c) =
      coefficientStageMap hAD (f (1 ⊗ₜ[R] c)) := by
  change (1 : D ⊗[R] B) * coefficientStageMap hAD (f (1 ⊗ₜ[R] c)) = _
  exact one_mul _

/-- Scalar linearity of a map on a pure tensor, with its actual left
coefficient algebra retained. -/
theorem scalarTensorMap_tmul {A : Type*} [CommRing A] [Algebra R A]
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B) (a : A) (c : C) :
    f (a ⊗ₜ[R] c) = (a ⊗ₜ[R] (1 : B)) * f (1 ⊗ₜ[R] c) := by
  calc
    f (a ⊗ₜ[R] c) =
        f ((algebraMap A (A ⊗[R] C) a) * (1 ⊗ₜ[R] c)) := by
      congr 1
      simp [Algebra.TensorProduct.algebraMap_apply]
    _ = (a ⊗ₜ[R] (1 : B)) * f (1 ⊗ₜ[R] c) := by
      rw [map_mul, f.commutes]
      rfl

theorem coefficientStageScalarMapExtension_square
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B) :
    (coefficientStageMap hAD).comp (f.restrictScalars R) =
      ((coefficientStageScalarMapExtension hAD f).restrictScalars R).comp
        (coefficientStageMap hAD) := by
  apply Algebra.TensorProduct.ext'
  intro a c
  change coefficientStageMap hAD (f (a ⊗ₜ[R] c)) =
    coefficientStageScalarMapExtension hAD f ((Subalgebra.inclusion hAD a) ⊗ₜ[R] c)
  rw [scalarTensorMap_tmul f a c, map_mul,
    scalarTensorMap_tmul (coefficientStageScalarMapExtension hAD f)
      (Subalgebra.inclusion hAD a) c,
    coefficientStageScalarMapExtension_one_tmul]
  rfl

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_square

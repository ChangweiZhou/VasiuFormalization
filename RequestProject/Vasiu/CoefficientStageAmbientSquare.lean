import RequestProject.Vasiu.CoefficientStageScalarMapExtension

/-! Coefficient inclusions and literal ambient squares for the same extended
scalar-linear maps. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

theorem tensorCoefficientMap_comp_coefficientStageMap
    {A D : Subalgebra R S} (hAD : A ≤ D) :
    (tensorCoefficientMap D (B := B)).comp (coefficientStageMap hAD) =
      tensorCoefficientMap A := by
  apply Algebra.TensorProduct.ext'
  intro a b
  rfl

theorem coefficientStageScalarMapExtension_ambient_square
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (g : S ⊗[R] C →ₐ[S] S ⊗[R] B)
    (h : (tensorCoefficientMap A).comp (f.restrictScalars R) =
      (g.restrictScalars R).comp (tensorCoefficientMap A)) :
    (tensorCoefficientMap D).comp
        ((coefficientStageScalarMapExtension hAD f).restrictScalars R) =
      (g.restrictScalars R).comp (tensorCoefficientMap D) := by
  apply Algebra.TensorProduct.ext'
  intro d c
  change tensorCoefficientMap D
    (coefficientStageScalarMapExtension hAD f (d ⊗ₜ[R] c)) =
      g ((d : S) ⊗ₜ[R] c)
  rw [scalarTensorMap_tmul (coefficientStageScalarMapExtension hAD f) d c,
    map_mul, coefficientStageScalarMapExtension_one_tmul,
    scalarTensorMap_tmul g (d : S) c]
  have hv : tensorCoefficientMap D (coefficientStageMap hAD (f (1 ⊗ₜ[R] c))) =
      tensorCoefficientMap A (f (1 ⊗ₜ[R] c)) :=
    DFunLike.congr_fun (tensorCoefficientMap_comp_coefficientStageMap hAD)
      (f (1 ⊗ₜ[R] c))
  have hf : tensorCoefficientMap A (f (1 ⊗ₜ[R] c)) = g (1 ⊗ₜ[R] c) := by
    exact DFunLike.congr_fun h (1 ⊗ₜ[R] c)
  rw [hv,hf]
  rfl

end VasiuICM
#print axioms VasiuICM.tensorCoefficientMap_comp_coefficientStageMap
#print axioms VasiuICM.coefficientStageScalarMapExtension_ambient_square

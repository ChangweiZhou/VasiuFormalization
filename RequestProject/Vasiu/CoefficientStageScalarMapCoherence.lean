import RequestProject.Vasiu.CoefficientStageScalarMapExtension

/-! Extension of the same scalar-linear maps preserves identity and composition. -/
noncomputable section
universe u v w z t
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z} {T : Type t}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
  [CommRing T] [Algebra R T]

theorem coefficientStageScalarMapExtension_comp
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (g : A ⊗[R] B →ₐ[A] A ⊗[R] T) :
    coefficientStageScalarMapExtension hAD (g.comp f) =
      (coefficientStageScalarMapExtension hAD g).comp
        (coefficientStageScalarMapExtension hAD f) := by
  have hgen (c : C) :
      coefficientStageScalarMapExtension hAD (g.comp f) (1 ⊗ₜ[R] c) =
        coefficientStageScalarMapExtension hAD g
          (coefficientStageScalarMapExtension hAD f (1 ⊗ₜ[R] c)) := by
    rw [coefficientStageScalarMapExtension_one_tmul,
      coefficientStageScalarMapExtension_one_tmul]
    exact DFunLike.congr_fun (coefficientStageScalarMapExtension_square hAD g)
      (f (1 ⊗ₜ[R] c))
  apply Algebra.TensorProduct.ext'
  intro d c
  change coefficientStageScalarMapExtension hAD (g.comp f) (d ⊗ₜ[R] c) =
    coefficientStageScalarMapExtension hAD g
      (coefficientStageScalarMapExtension hAD f (d ⊗ₜ[R] c))
  have hcoef : coefficientStageScalarMapExtension hAD g (d ⊗ₜ[R] (1 : B)) =
      d ⊗ₜ[R] (1 : T) := (coefficientStageScalarMapExtension hAD g).commutes d
  rw [scalarTensorMap_tmul (coefficientStageScalarMapExtension hAD (g.comp f)) d c,
    scalarTensorMap_tmul (coefficientStageScalarMapExtension hAD f) d c,
    map_mul, hcoef, hgen]

theorem coefficientStageScalarMapExtension_id
    {A D : Subalgebra R S} (hAD : A ≤ D) :
    coefficientStageScalarMapExtension hAD (AlgHom.id A (A ⊗[R] B)) =
      AlgHom.id D (D ⊗[R] B) := by
  apply Algebra.TensorProduct.ext'
  intro d b
  change coefficientStageScalarMapExtension hAD (AlgHom.id A (A ⊗[R] B))
    (d ⊗ₜ[R] b) = d ⊗ₜ[R] b
  rw [scalarTensorMap_tmul, coefficientStageScalarMapExtension_one_tmul]
  change (d ⊗ₜ[R] (1 : B)) * (1 ⊗ₜ[R] b) = d ⊗ₜ[R] b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_comp
#print axioms VasiuICM.coefficientStageScalarMapExtension_id

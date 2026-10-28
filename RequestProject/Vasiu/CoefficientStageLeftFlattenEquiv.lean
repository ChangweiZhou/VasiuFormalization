import RequestProject.Vasiu.CoefficientStageRightFlattenNaturality
import RequestProject.Vasiu.TensorLiftSurjectiveConjugation

/-! Native left tensor cancellation identifies the SAME nested coefficient
stage with its literal flattened carrier, preserving each extended map. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
variable (E : Subalgebra R0 R) (T : Subalgebra E R)
variable (B : Type u) [CommRing B] [Algebra R0 B]

def coefficientStageLeftFlattenEquiv :
    T ⊗[E] (E ⊗[R0] B) ≃ₐ[T] T ⊗[R0] B :=
  Algebra.TensorProduct.cancelBaseChange R0 E T T B

theorem coefficientStageLeftFlattenEquiv_includeRight :
    ((coefficientStageLeftFlattenEquiv E T B).toAlgHom.restrictScalars R0).comp
      ((Algebra.TensorProduct.includeRight :
        E ⊗[R0] B →ₐ[E] T ⊗[E] (E ⊗[R0] B)).restrictScalars R0) =
      (show E ⊗[R0] B →ₐ[R0] T ⊗[R0] B from
        coefficientStageMap (le_flattenCoefficientStage E T)) := by
  apply Algebra.TensorProduct.ext'
  intro e b
  change Algebra.TensorProduct.cancelBaseChange R0 E T T B (1 ⊗ₜ[E] (e ⊗ₜ[R0] b)) =
    (Subalgebra.inclusion (le_flattenCoefficientStage E T) e) ⊗ₜ[R0] b
  rw [Algebra.TensorProduct.cancelBaseChange_tmul]
  change ((algebraMap E T e * 1) ⊗ₜ[R0] b) =
    (Subalgebra.inclusion (le_flattenCoefficientStage E T) e) ⊗ₜ[R0] b
  rw [mul_one]
  rfl

theorem coefficientStageLeftFlattenEquiv_one_tmul (y : E ⊗[R0] B) :
    coefficientStageLeftFlattenEquiv E T B (1 ⊗ₜ[E] y) =
      (show T ⊗[R0] B from coefficientStageMap (le_flattenCoefficientStage E T) y) :=
  AlgHom.congr_fun (coefficientStageLeftFlattenEquiv_includeRight E T B) y

theorem coefficientStageLeftFlattenEquiv_tmul (t : T) (y : E ⊗[R0] B) :
    coefficientStageLeftFlattenEquiv E T B (t ⊗ₜ[E] y) =
      t • (show T ⊗[R0] B from coefficientStageMap (le_flattenCoefficientStage E T) y) := by
  have h := (coefficientStageLeftFlattenEquiv E T B).toLinearMap.map_smul t (1 ⊗ₜ[E] y)
  change coefficientStageLeftFlattenEquiv E T B (t • (1 ⊗ₜ[E] y)) =
    t • coefficientStageLeftFlattenEquiv E T B (1 ⊗ₜ[E] y) at h
  simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one,
    coefficientStageLeftFlattenEquiv_one_tmul] using h

variable {B} {C : Type u} [CommRing C] [Algebra R0 C]

/-- The SAME flattened extension, with its definitionally identical scalar
carrier explicitly presented as T to keep instance search bounded. -/
def coefficientStageLeftFlattenMap
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) : T ⊗[R0] B →ₐ[T] T ⊗[R0] C :=
  coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f

theorem coefficientStageLeftFlattenEquiv_naturality_tmul
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) (t : T) (y : E ⊗[R0] B) :
    coefficientStageLeftFlattenEquiv E T C (t ⊗ₜ[E] f y) =
    coefficientStageLeftFlattenMap E T f
      (coefficientStageLeftFlattenEquiv E T B (t ⊗ₜ[E] y)) := by
  rw [coefficientStageLeftFlattenEquiv_tmul,coefficientStageLeftFlattenEquiv_tmul]
  have hm := (coefficientStageLeftFlattenMap E T f).toLinearMap.map_smul t
    (show T ⊗[R0] B from coefficientStageMap (le_flattenCoefficientStage E T) y)
  change coefficientStageLeftFlattenMap E T f
      (t • (show T ⊗[R0] B from coefficientStageMap (le_flattenCoefficientStage E T) y)) =
    t • coefficientStageLeftFlattenMap E T f
      (coefficientStageMap (le_flattenCoefficientStage E T) y) at hm
  rw [hm]
  exact congrArg (fun z : T ⊗[R0] C => t • z)
    (AlgHom.congr_fun (coefficientStageScalarMapExtension_square
      (le_flattenCoefficientStage E T) f) y)

theorem coefficientStageLeftFlattenEquiv_naturality
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) (x : T ⊗[E] (E ⊗[R0] B)) :
    coefficientStageLeftFlattenEquiv E T C
      (Algebra.TensorProduct.map (AlgHom.id T T) f x) =
    coefficientStageLeftFlattenMap E T f
      (coefficientStageLeftFlattenEquiv E T B x) := by
  have heq : (coefficientStageLeftFlattenEquiv E T C).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id T T) f) =
      (coefficientStageLeftFlattenMap E T f).comp
        (coefficientStageLeftFlattenEquiv E T B).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro t y
    exact coefficientStageLeftFlattenEquiv_naturality_tmul E T f t y
  exact AlgHom.congr_fun heq x

end VasiuICM
#print axioms VasiuICM.coefficientStageLeftFlattenEquiv
#print axioms VasiuICM.coefficientStageLeftFlattenEquiv_naturality_tmul
#print axioms VasiuICM.coefficientStageLeftFlattenEquiv_naturality

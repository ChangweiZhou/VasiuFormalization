import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Smooth.Basic

/-! A nested finite coefficient stage is flattened by native restriction
of scalars, keeping the SAME subset and literal coefficient maps. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
variable {C : Type u} {R : Type v} [CommRing C] [CommRing R] [Algebra C R]

/-- The flattened ring is not an independently chosen approximation. -/
def flattenCoefficientStage (D : Subalgebra C R) (E : Subalgebra D R) : Subalgebra C R :=
  E.restrictScalars C

theorem flattenCoefficientStage_carrier (D : Subalgebra C R) (E : Subalgebra D R) :
    (flattenCoefficientStage D E : Set R) = (E : Set R) := rfl

theorem le_flattenCoefficientStage (D : Subalgebra C R) (E : Subalgebra D R) :
    D ≤ flattenCoefficientStage D E := by
  intro r hr
  exact E.algebraMap_mem (⟨r,hr⟩ : D)

theorem flattenCoefficientStage_fg (D : Subalgebra C R) (hD : D.FG)
    (E : Subalgebra D R) (hE : E.FG) : (flattenCoefficientStage D E).FG := by
  have hCD : Algebra.FiniteType C D := (Subalgebra.fg_iff_finiteType D).mp hD
  have hDE : Algebra.FiniteType D E := (Subalgebra.fg_iff_finiteType E).mp hE
  have hCE : Algebra.FiniteType C E := Algebra.FiniteType.trans hCD hDE
  exact (Subalgebra.fg_iff_finiteType (flattenCoefficientStage D E)).mpr hCE

/-- Identity on the actual ambient elements, retaining the C-algebra structure. -/
def flattenCoefficientStageEquiv (D : Subalgebra C R) (E : Subalgebra D R) :
    E ≃ₐ[C] flattenCoefficientStage D E :=
  AlgEquiv.ofCommutes (RingEquiv.refl E) (fun _ => rfl)

@[simp] theorem flattenCoefficientStageEquiv_apply (D : Subalgebra C R)
    (E : Subalgebra D R) (x : E) :
    (flattenCoefficientStageEquiv D E x : R) = (x : R) := rfl

theorem flattenCoefficientStage_val (D : Subalgebra C R) (E : Subalgebra D R) :
    (flattenCoefficientStage D E).val.comp (flattenCoefficientStageEquiv D E).toAlgHom =
      E.val.restrictScalars C := by
  ext x
  rfl

variable {B : Type w} [CommRing B] [Algebra C B]

/-- The tensor identification is induced by the literal identity coefficient map. -/
def flattenCoefficientStageTensorEquiv (D : Subalgebra C R) (E : Subalgebra D R) :
    E ⊗[C] B ≃ₐ[C] (flattenCoefficientStage D E) ⊗[C] B :=
  Algebra.TensorProduct.congr (flattenCoefficientStageEquiv D E) (AlgEquiv.refl : B ≃ₐ[C] B)

@[simp] theorem flattenCoefficientStageTensorEquiv_tmul
    (D : Subalgebra C R) (E : Subalgebra D R) (e : E) (b : B) :
    flattenCoefficientStageTensorEquiv (B := B) D E (e ⊗ₜ[C] b) =
      flattenCoefficientStageEquiv D E e ⊗ₜ[C] b := rfl

/-- Native restriction of scalars retains the same carrier ring and same
left tensor action, so actual smoothness survives flattening without descent. -/
theorem flattenCoefficientStage_smooth (D : Subalgebra C R) (E : Subalgebra D R)
    (h : Algebra.Smooth E (E ⊗[C] B)) :
    Algebra.Smooth (flattenCoefficientStage D E) ((flattenCoefficientStage D E) ⊗[C] B) := by
  exact h

end VasiuICM
#print axioms VasiuICM.flattenCoefficientStage_fg
#print axioms VasiuICM.flattenCoefficientStage_val
#print axioms VasiuICM.flattenCoefficientStageTensorEquiv
#print axioms VasiuICM.flattenCoefficientStage_smooth

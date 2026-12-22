import RequestProject.Vasiu.CoefficientStageExtensionInverse

noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

private theorem coefficient_stage_map_comp {B : Type*} [CommRing B] [Algebra R B]
    {A D E : Subalgebra R S} (hAD : A ≤ D) (hDE : D ≤ E) :
    (coefficientStageMap (B := B) hDE).comp (coefficientStageMap hAD) =
      coefficientStageMap (hAD.trans hDE) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  rfl

/-- Both finite-stage generator identities are preserved for the SAME maps
at a common coefficient stage, yielding genuine inverse scalar-linear maps. -/
theorem coefficient_stage_common_inverse_maps
    {B : Type w} {C : Type z} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (A D₁ D₂ : Subalgebra R S) (hA₁ : A ≤ D₁) (hA₂ : A ≤ D₂)
    (hD₁ : D₁.FG) (hD₂ : D₂.FG)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (h : A ⊗[R] B →ₐ[A] A ⊗[R] C)
    (h₁ : (coefficientStageMap hA₁).comp
      (((h.comp f).restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hA₁).comp Algebra.TensorProduct.includeRight)
    (h₂ : (coefficientStageMap hA₂).comp
      (((f.comp h).restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hA₂).comp Algebra.TensorProduct.includeRight) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      (coefficientStageScalarMapExtension hAD h).comp
        (coefficientStageScalarMapExtension hAD f) = AlgHom.id D _ ∧
      (coefficientStageScalarMapExtension hAD f).comp
        (coefficientStageScalarMapExtension hAD h) = AlgHom.id D _ := by
  let iC : C →ₐ[R] A ⊗[R] C := Algebra.TensorProduct.includeRight
  let iB : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  let D := D₁ ⊔ D₂
  have hAD : A ≤ D := hA₁.trans le_sup_left
  have hC' : (coefficientStageMap hAD).comp
      (((h.comp f).restrictScalars R).comp iC) = (coefficientStageMap hAD).comp iC := by
    have hpush := congrArg (fun k => (coefficientStageMap (B := C)
      (show D₁ ≤ D from le_sup_left)).comp k) h₁
    simpa only [← AlgHom.comp_assoc, coefficient_stage_map_comp] using! hpush
  have hB' : (coefficientStageMap hAD).comp
      (((f.comp h).restrictScalars R).comp iB) = (coefficientStageMap hAD).comp iB := by
    have hpush := congrArg (fun k => (coefficientStageMap (B := B)
      (show D₂ ≤ D from le_sup_right)).comp k) h₂
    simpa only [← AlgHom.comp_assoc, coefficient_stage_map_comp] using! hpush
  exact ⟨D,hAD,hD₁.sup hD₂,
    coefficientStageScalarMapExtension_leftInverse hAD f h hC',
    coefficientStageScalarMapExtension_leftInverse hAD h f hB'⟩

end VasiuICM
#print axioms VasiuICM.coefficient_stage_common_inverse_maps

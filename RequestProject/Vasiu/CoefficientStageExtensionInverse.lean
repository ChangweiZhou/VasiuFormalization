import RequestProject.Vasiu.CoefficientInverseAmbientComparison

noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- One actual coefficient-stage generator identity implies the corresponding
inverse identity for the same extended scalar-linear maps. -/
theorem coefficientStageScalarMapExtension_leftInverse
    {B : Type w} {C : Type z} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (h : A ⊗[R] B →ₐ[A] A ⊗[R] C)
    (heq : (coefficientStageMap hAD).comp
      (((h.comp f).restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hAD).comp Algebra.TensorProduct.includeRight) :
    (coefficientStageScalarMapExtension hAD h).comp
      (coefficientStageScalarMapExtension hAD f) = AlgHom.id D _ := by
  let fD := coefficientStageScalarMapExtension hAD f
  let hD := coefficientStageScalarMapExtension hAD h
  have hCD (c : C) : hD (fD (1 ⊗ₜ[R] c)) = (1 ⊗ₜ[R] c) := by
    dsimp only [fD,hD]
    rw [coefficientStageScalarMapExtension_one_tmul]
    have hnat := DFunLike.congr_fun (coefficientStageScalarMapExtension_square hAD h)
      (f (1 ⊗ₜ[R] c))
    change coefficientStageMap hAD (h (f (1 ⊗ₜ[R] c))) =
      hD (coefficientStageMap hAD (f (1 ⊗ₜ[R] c))) at hnat
    rw [← hnat]
    exact DFunLike.congr_fun heq c
  apply Algebra.TensorProduct.ext'
  intro d c
  rw [scalarTensorMap_tmul]
  change (d ⊗ₜ[R] (1 : C)) * hD (fD (1 ⊗ₜ[R] c)) = d ⊗ₜ[R] c
  rw [hCD]
  simp

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_leftInverse

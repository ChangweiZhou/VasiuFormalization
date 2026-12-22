import RequestProject.Vasiu.CoefficientStageExtensionBijective

noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

theorem coefficientStageScalarMapExtension_surjective
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f : A ⊗[R] B →ₐ[A] A ⊗[R] C) (hf : Function.Surjective f) :
    Function.Surjective (coefficientStageScalarMapExtension hAD f) := by
  let g := coefficientStageScalarMapExtension hAD f
  have hone (c : C) : (1 : D) ⊗ₜ[R] c ∈ g.range := by
    obtain ⟨z,hz⟩ := hf ((1:A) ⊗ₜ[R] c)
    refine ⟨coefficientStageMap hAD z,?_⟩
    have hh := DFunLike.congr_fun (coefficientStageScalarMapExtension_square hAD f).symm z
    change g (coefficientStageMap hAD z) = coefficientStageMap hAD (f z) at hh
    change g (coefficientStageMap hAD z) = (1:D) ⊗ₜ[R] c
    rw [hh,hz]
    rfl
  intro y
  have hy : y ∈ g.range := by
    induction y using TensorProduct.induction_on with
    | zero => exact g.range.zero_mem
    | add x y hx hy => exact g.range.add_mem hx hy
    | tmul d c =>
      have hh := g.range.smul_mem (hone c) d
      simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using! hh
  exact hy

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_surjective

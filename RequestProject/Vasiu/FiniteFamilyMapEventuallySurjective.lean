import RequestProject.Vasiu.FiniteTypeMapEventuallySurjective
import RequestProject.Vasiu.CoefficientStageExtensionSurjective
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

noncomputable section
universe u v w z t
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem tensor_map_surjective_coefficient_stage_mono
    {B : Type w} {C : Type z} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    {A D : Subalgebra R S} (hAD : A ≤ D) (f : B →ₐ[R] C)
    (hf : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) f)) :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id D D) f) := by
  have hh := coefficientStageScalarMapExtension_surjective hAD
    (Algebra.TensorProduct.map (AlgHom.id A A) f) hf
  rw [coefficientStageScalarMapExtension_tensorMap] at hh
  exact hh

theorem finite_family_maps_eventually_surjective
    {ι : Type t} [Fintype ι]
    (B : ι → Type w) (C : ι → Type z)
    [∀ i, CommRing (B i)] [∀ i, CommRing (C i)]
    [∀ i, Algebra R (B i)] [∀ i, Algebra R (C i)]
    [∀ i, Algebra.FiniteType R (C i)]
    (f : ∀ i, B i →ₐ[R] C i)
    (A : Subalgebra R S) (hA : A.FG)
    (hf : ∀ i, Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) (f i))) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      ∀ i, Function.Surjective (Algebra.TensorProduct.map (AlgHom.id D D) (f i)) := by
  classical
  have hind (i : ι) := finite_type_map_eventually_surjective (f i) A hA (hf i)
  choose E hAE hE hs using hind
  obtain ⟨D,hAD,hD,hED⟩ := finite_coefficient_stages_common_upper_bound A hA E hE
  refine ⟨D,hAD,hD,?_⟩
  intro i
  exact tensor_map_surjective_coefficient_stage_mono (hED i) (f i) (hs i)

end VasiuICM
#print axioms VasiuICM.tensor_map_surjective_coefficient_stage_mono
#print axioms VasiuICM.finite_family_maps_eventually_surjective

import RequestProject.Vasiu.FinitePresentationMapEventuallyBijective
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

/-! One finite coefficient stage makes an entire finite family of SAME
fixed maps bijective; bijectivity persists under every further enlargement. -/
noncomputable section
universe u v w z t
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem tensor_map_bijective_coefficient_stage_mono
    {B : Type w} {C : Type z} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    {A D : Subalgebra R S} (hAD : A ≤ D) (f : B →ₐ[R] C)
    (hf : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id A A) f)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id D D) f) := by
  let e := AlgEquiv.ofBijective (Algebra.TensorProduct.map (AlgHom.id A A) f) hf
  have hh := coefficientStageScalarMapExtension_equiv_bijective hAD e
  change Function.Bijective (coefficientStageScalarMapExtension hAD
    (Algebra.TensorProduct.map (AlgHom.id A A) f)) at hh
  rw [coefficientStageScalarMapExtension_tensorMap] at hh
  exact hh

theorem finite_family_maps_eventually_bijective
    {ι : Type t} [Fintype ι]
    (B : ι → Type w) (C : ι → Type z)
    [∀ i, CommRing (B i)] [∀ i, CommRing (C i)]
    [∀ i, Algebra R (B i)] [∀ i, Algebra R (C i)]
    [∀ i, Algebra.FinitePresentation R (B i)] [∀ i, Algebra.FinitePresentation R (C i)]
    (f : ∀ i, B i →ₐ[R] C i)
    (A : Subalgebra R S) (hA : A.FG)
    (hf : ∀ i, Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S) (f i))) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      ∀ i, Function.Bijective (Algebra.TensorProduct.map (AlgHom.id D D) (f i)) := by
  classical
  have hind (i : ι) := finite_presentation_map_eventually_bijective (f i) A hA (hf i)
  choose E hAE hE hbij using hind
  obtain ⟨D,hAD,hD,hED⟩ := finite_coefficient_stages_common_upper_bound A hA E hE
  refine ⟨D,hAD,hD,?_⟩
  intro i
  exact tensor_map_bijective_coefficient_stage_mono (hED i) (f i) (hbij i)

end VasiuICM
#print axioms VasiuICM.tensor_map_bijective_coefficient_stage_mono
#print axioms VasiuICM.finite_family_maps_eventually_bijective

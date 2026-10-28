import RequestProject.Vasiu.CoefficientStageMapEqualityExtension
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

/-! Finite actual diagram relations hold simultaneously at one finite stage,
on the SAME coherently extended maps. -/
noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem finite_family_scalar_map_equalities_descend
    {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (I : ∀ i, Ideal (MvPolynomial (Fin (n i)) R))
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (A : Subalgebra R S) (hA : A.FG)
    (f g : ∀ i, A ⊗[R] (MvPolynomial (Fin (n i)) R ⧸ I i) →ₐ[A] A ⊗[R] B i)
    (heq : ∀ i, (tensorCoefficientMap A).comp ((f i).restrictScalars R) =
      (tensorCoefficientMap A).comp ((g i).restrictScalars R)) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      ∀ i, coefficientStageScalarMapExtension hAD (f i) =
        coefficientStageScalarMapExtension hAD (g i) := by
  classical
  choose D hAD hD hrel using fun i =>
    finite_type_scalar_map_generator_equality_descends (n i) (I i) A hA (f i) (g i) (heq i)
  obtain ⟨E,hAE,hE,hDE⟩ := finite_coefficient_stages_common_upper_bound A hA D hD
  refine ⟨E,hAE,hE,?_⟩
  intro i
  exact coefficientStageScalarMapExtension_eq_of_smaller_stage
    (hAD i) (hDE i) (f i) (g i) (hrel i)

end VasiuICM
#print axioms VasiuICM.finite_family_scalar_map_equalities_descend

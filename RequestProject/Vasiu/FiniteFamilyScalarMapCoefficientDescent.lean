import RequestProject.Vasiu.FiniteCoefficientStageUpperBound
import RequestProject.Vasiu.FinitePresentationScalarMapDescent
import RequestProject.Vasiu.CoefficientStageAmbientSquare

/-! A finite family of actual scalar-linear maps descends to ONE coefficient
stage, retaining every actual ambient square. Source presentations may vary;
target algebras may vary and need not even be finitely presented. -/
noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem finite_family_scalar_maps_coefficients_descend
    {ι : Type*} [Fintype ι]
    (n r : ι → ℕ) (p : ∀ i, Fin (r i) → MvPolynomial (Fin (n i)) R)
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (A : Subalgebra R S) (hA : A.FG)
    (f : ∀ i, S ⊗[R] (MvPolynomial (Fin (n i)) R ⧸ Ideal.span (Set.range (p i))) →ₐ[S]
      S ⊗[R] B i) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      ∃ f₀ : ∀ i, D ⊗[R] (MvPolynomial (Fin (n i)) R ⧸ Ideal.span (Set.range (p i))) →ₐ[D]
        D ⊗[R] B i,
      ∀ i, (tensorCoefficientMap D).comp ((f₀ i).restrictScalars R) =
        ((f i).restrictScalars R).comp (tensorCoefficientMap D) := by
  classical
  choose D hAD hD fD hfD using fun i =>
    finite_presentation_scalar_map_descends (n i) (r i) (p i) A hA (f i)
  obtain ⟨E,hAE,hE,hDE⟩ := finite_coefficient_stages_common_upper_bound A hA D hD
  refine ⟨E,hAE,hE,fun i => coefficientStageScalarMapExtension (hDE i) (fD i),?_⟩
  intro i
  exact coefficientStageScalarMapExtension_ambient_square (hDE i) (fD i) (f i) (hfD i)

end VasiuICM
#print axioms VasiuICM.finite_family_scalar_maps_coefficients_descend

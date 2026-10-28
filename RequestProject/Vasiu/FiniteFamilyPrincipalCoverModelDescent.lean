import RequestProject.Vasiu.PrincipalCoverModelCoefficientDescent
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound
import RequestProject.Vasiu.CoefficientStageAmbientSquare
import RequestProject.Vasiu.FiniteCanonicalAwayCoverDescent

/-! All original source-chart principal covers descend to ONE common stage,
with SAME model comparisons, exact denominator readbacks and unit ideals. -/
noncomputable section
universe u v w z t k
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

 theorem finite_family_principal_cover_models_descend
    {ι : Type t} [Fintype ι] (B : ι → Type w) (T : ι → Type z)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, CommRing (T i)]
    (κ : ι → Type k) [∀ i, Fintype (κ i)]
    (e : ∀ i, S ⊗[R] B i ≃+* T i) (d : ∀ i, κ i → T i)
    (hc : ∀ i, Ideal.span (Set.range (d i)) = ⊤)
    (A : Subalgebra R S) (hA : A.FG) :
    ∃ E : Subalgebra R S, A ≤ E ∧ E.FG ∧
      ∃ b : ∀ i, κ i → E ⊗[R] B i,
        (∀ i j, e i (tensorCoefficientMap E (b i j)) = d i j) ∧
        ∀ i, Ideal.span (Set.range (b i)) = ⊤ := by
  classical
  have hi (i : ι) := principal_cover_model_coefficients_descend A hA (e i) (d i) (hc i)
  choose D hAD hD b hb hspan using hi
  obtain ⟨E,hAE,hE,hDE⟩ := finite_coefficient_stages_common_upper_bound A hA D hD
  let bE (i : ι) (j : κ i) : E ⊗[R] B i := coefficientStageMap (hDE i) (b i j)
  refine ⟨E,hAE,hE,bE,?_,?_⟩
  · intro i j
    have hh := DFunLike.congr_fun
      (tensorCoefficientMap_comp_coefficientStageMap (B := B i) (hDE i)) (b i j)
    change tensorCoefficientMap E (bE i j) = tensorCoefficientMap (D i) (b i j) at hh
    exact (congrArg (e i) hh).trans (hb i j)
  · intro i
    exact finite_unitIdeal_map (b i) (coefficientStageMap (hDE i)).toRingHom (hspan i)

end VasiuICM
#print axioms VasiuICM.finite_family_principal_cover_models_descend

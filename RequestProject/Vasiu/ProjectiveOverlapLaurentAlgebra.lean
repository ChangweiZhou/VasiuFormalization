import RequestProject.Vasiu.ProjectiveLineLaurentOverlapSections
import RequestProject.Vasiu.ProjectiveChartPolynomialAlgebra

/-! Actual overlap Laurent coordinates preserve the ORIGINAL structural
K-action. Both polynomial restriction formulas retain the original chart maps. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

lemma secEquiv₀_chartPolynomial (K : Type u) [Field K] (p : Polynomial K) :
    secEquiv₀ K (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p) = p := by
  change (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2).symm
    (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p) = p
  exact RingEquiv.symm_apply_apply _ _

lemma secEquiv₁_chartPolynomial (K : Type u) [Field K] (p : Polynomial K) :
    secEquiv₁ K (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p) = p := by
  change (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2).symm
    (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p) = p
  exact RingEquiv.symm_apply_apply _ _

def overlapLaurentAlgEquiv (K : Type u) [Field K] :
    letI := (p1Struct K).sectionsAlgebra (U₀ K ⊓ U₁ K)
    Γ(P1Proj K,U₀ K ⊓ U₁ K) ≃ₐ[K] LaurentPolynomial K := by
  letI := (p1Struct K).sectionsAlgebra (U₀ K ⊓ U₁ K)
  letI := (p1Struct K).sectionsAlgebra (U₀ K)
  refine (AlgEquiv.ofCommutes (secEquiv₀₁ K) (?_))
  intro k
  have hn := congrArg (fun f => f.hom k)
    ((p1Struct K).constToPresheaf.naturality
      (homOfLE (show U₀ K ⊓ U₁ K ≤ U₀ K from inf_le_left)).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hn
  change algebraMap K Γ(P1Proj K,U₀ K ⊓ U₁ K) k =
    resO inf_le_left (algebraMap K Γ(P1Proj K,U₀ K) k) at hn
  change secEquiv₀₁ K (algebraMap K Γ(P1Proj K,U₀ K ⊓ U₁ K) k) =
    algebraMap K (LaurentPolynomial K) k
  rw [hn, secEquiv₀₁_res₀]
  change Polynomial.toLaurent ((chartPolynomialAlgEquiv K 0 1 zero_ne_one_fin2).symm
    (algebraMap K Γ(P1Proj K,U₀ K) k)) = algebraMap K (LaurentPolynomial K) k
  rw [AlgEquiv.commutes]
  change Polynomial.toLaurent (Polynomial.C k) = LaurentPolynomial.C k
  exact Polynomial.toLaurent_C k

lemma overlapLaurentAlgEquiv_zero_restriction (K : Type u) [Field K]
    (p : Polynomial K) :
    letI := (p1Struct K).sectionsAlgebra (U₀ K ⊓ U₁ K)
    overlapLaurentAlgEquiv K
      (resO inf_le_left (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p)) =
    Polynomial.toLaurent p := by
  change secEquiv₀₁ K _ = _
  rw [secEquiv₀₁_res₀, secEquiv₀_chartPolynomial]

lemma overlapLaurentAlgEquiv_one_restriction (K : Type u) [Field K]
    (p : Polynomial K) :
    letI := (p1Struct K).sectionsAlgebra (U₀ K ⊓ U₁ K)
    overlapLaurentAlgEquiv K
      (resO inf_le_right (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p)) =
    LaurentPolynomial.invert (Polynomial.toLaurent p) := by
  change secEquiv₀₁ K _ = _
  rw [secEquiv₀₁_res₁, secEquiv₁_chartPolynomial]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.overlapLaurentAlgEquiv
#print axioms VasiuICM.ProjectiveLine.overlapLaurentAlgEquiv_one_restriction

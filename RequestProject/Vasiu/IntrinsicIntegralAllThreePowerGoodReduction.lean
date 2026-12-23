import RequestProject.Vasiu.IntrinsicAllThreePowerGoodReduction
import RequestProject.Vasiu.NativeIntegralHigherBasisShortNormalization

/-! Remove the short-equation restriction using one fixed integral change for
all finite levels. No compatible tower or good-reduction premise is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicIntegralAllThreePower_isGoodReduction
    (W : WeierstrassCurve R) [(W.baseChange K).IsElliptic]
    [IsMinimal R (W.baseChange K)] (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom,
      (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    HasGoodReduction R (W.baseChange K) := by
  obtain ⟨P,Q,hPQ⟩ := hfull 1
  obtain ⟨C,hu,hshort,hd,hmin,hell,P',Q',hb',hp',hq'⟩ :=
    exists_integralShort_minimal_higher_basis W h2 h3 (3^1) P Q hPQ
  letI := hshort
  letI := hmin
  letI := hell
  have he := map_variableChange W C (algebraMap R K)
  have hall : ∀ n : ℕ, ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme ((C • W).baseChange K)).hom,
      (projectiveCommGroupScheme ((C • W).baseChange K)).IsDrinfeldBasisOver (3^n) (𝟙 _) A B := by
    intro n
    obtain ⟨A,B,hAB⟩ := hfull n
    exact ⟨_,_,curveEqSectionEquiv_symm_basis (W.baseChange K)
      (C.map (algebraMap R K)) ((C • W).baseChange K) he (𝟙 _) (3^n) A B hAB⟩
  have hg := intrinsicAllThreePower_isGoodReduction (C • W) h2 h3 hall
  constructor
  have hv := hg.goodReduction
  erw [WeierstrassCurve.map_Δ] at hv ⊢
  simpa only [WeierstrassCurve.map_Δ, hd] using! hv

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicIntegralAllThreePower_isGoodReduction

import RequestProject.Vasiu.IntrinsicAllThreePowerGoodReduction

/-! The same actual good-reduction conclusion needs only the positive
3-power levels. The exponent-zero valuation root is the original value itself;
no level-one basis or coherent infinite tower is added to the hypotheses. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
open IsDedekindDomain.HeightOneSpectrum
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

 theorem intrinsicPositiveThreePower_isGoodReduction
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom,
      (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver (3^(n+1)) (𝟙 _) P Q) :
    HasGoodReduction R (W.baseChange K) := by
  constructor
  erw [WeierstrassCurve.map_Δ]
  by_cases hu : IsUnit W.Δ
  · rw [valuation_of_algebraMap, intValuation_eq_one_iff]
    intro hm
    exact (IsDiscreteValuationRing.maximalIdeal R).isPrime.ne_top
      ((IsDiscreteValuationRing.maximalIdeal R).asIdeal.eq_top_of_isUnit_mem hm hu)
  · have hd : algebraMap R K W.Δ ≠ 0 := by
      have h := (W.baseChange K).isUnit_Δ.ne_zero
      erw [WeierstrassCurve.map_Δ] at h
      exact h
    apply nativeValue_eq_one_of_all_threePower_roots
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ))
      (by simpa using! hd)
    intro n
    cases n with
    | zero =>
      exact ⟨valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K W.Δ), by simp⟩
    | succ n =>
      obtain ⟨P,Q,hPQ⟩ := hfull n
      obtain ⟨V,_,_,_,_,hroot⟩ :=
        intrinsicFiniteThreePower_exists_nodal_model_root h2 h3 (n+1) W hu P Q hPQ
      exact ⟨valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K V.Δ), hroot⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicPositiveThreePower_isGoodReduction

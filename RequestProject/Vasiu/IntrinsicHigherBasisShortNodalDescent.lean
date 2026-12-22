import RequestProject.Vasiu.IntrinsicHigherBasisAlignedNodalStep
import RequestProject.Vasiu.DeuringThreeNormalizedHigherTargetBasis
import RequestProject.Vasiu.DeuringThreeIntegralTargetBasisTransport
import RequestProject.Vasiu.NativeIntegralHigherBasisShortNormalization

/-! Actual one-step nodal descent from the original higher intrinsic basis.
The target is again an integral SHORT minimal equation, with the true lower
full basis and the exact cubed discriminant valuation. Neither a cyclic
quotient nor shortness of the intermediate Deuring target is assumed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
open DeuringThreeCandidate IsDedekindDomain.HeightOneSpectrum
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicHigherBasis_exists_short_nodal_descent
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hΔ : ¬ IsUnit W.Δ)
    (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (hb : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver (3*3^n) (𝟙 _) P Q) :
    ∃ V : WeierstrassCurve R,
      V.IsShortNF ∧ IsMinimal R (V.baseChange K) ∧ ¬ IsUnit V.Δ ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.Δ))^3 ∧
      ∃ hell : (V.baseChange K).IsElliptic,
      letI := hell
      ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
          (projectiveCommGroupScheme (V.baseChange K)).hom,
        (projectiveCommGroupScheme (V.baseChange K)).IsDrinfeldBasisOver (3^n) (𝟙 _) P' Q' := by
  obtain ⟨x,y,s,a,b,hnorm,hsource,A,B,hAB,hA,hd,hm,hmt,hell,hnon,hc,hv⟩ :=
    intrinsicHigherBasis_exists_aligned_minimal_nodal_step W h2 h3 hΔ n P Q hb
  letI : (sourceCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic := hsource
  letI : (targetCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic :=
    target_isElliptic (algebraMap R K a) (algebraMap R K b)
  letI : ((targetCurve a b).baseChange K).IsElliptic := hell
  letI : IsMinimal R ((targetCurve a b).baseChange K) := hmt
  have hmap : algebraMap R K (3 : R) = (3 : K) := map_natCast (algebraMap R K) 3
  have h3K : IsUnit (3 : K) := by simpa only [hmap] using! h3.map (algebraMap R K)
  obtain ⟨C,D,hCD⟩ := exists_normalized_threePower_target_basis
    (algebraMap R K a) (algebraMap R K b) h3K n A B hAB hA
  let E := deuringIntegralTargetSectionEquiv (K := K) a b
  have ht := deuringIntegralTargetSectionEquiv_basis a b (3^n) C D hCD
  obtain ⟨T,hu,hshort,hdelta,hminimal,hell',P',Q',hb',hP',hQ'⟩ :=
    exists_integralShort_minimal_higher_basis (targetCurve a b) h2 h3 (3^n) (E C) (E D) ht
  refine ⟨T • targetCurve a b, hshort, hminimal, ?_, ?_, hell', P', Q', hb'⟩
  · simpa only [hdelta] using! hnon
  · simpa only [hdelta] using! hv

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicHigherBasis_exists_short_nodal_descent

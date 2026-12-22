import RequestProject.Vasiu.IntrinsicThreeBasisMinimalNodalStep
import RequestProject.Vasiu.IntegralTangentNormalizedSection

/-! The produced nodal coefficient step is aligned with the actual selected
original full-basis section through the native projective variable-change iso.
No point-label, scheme-compatibility, or target full-level premise is supplied. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
open WeierstrassCurve NativeThreeTorsionTangentNormalization DeuringThreeCandidate
open IsDedekindDomain.HeightOneSpectrum
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicThreeBasis_exists_aligned_minimal_nodal_step
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hΔ : ¬ IsUnit W.Δ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ (i : Fin 4) (x y s a b : R)
      (hnorm : integralTangentChange x s y • W = sourceCurve a b),
      affineAlgSection ((sourceCurve a b).baseChange K)
          (affineEquationAlgHom _ (tangentNormalizedZeroEquation (K := K) a b)) ≫
        (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
          ((integralTangentChange x s y).map (algebraMap R K))
          ((sourceCurve a b).baseChange K)
          (integralTangentChange_baseChange_curve_eq W x s y a b hnorm)).hom =
        ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection P Q i).val ∧
      (sourceCurve a b).Δ = W.Δ ∧
      IsMinimal R ((sourceCurve a b).baseChange K) ∧
      IsMinimal R ((targetCurve a b).baseChange K) ∧
      ((targetCurve a b).baseChange K).IsElliptic ∧
      ¬ IsUnit (targetCurve a b).Δ ∧ IsUnit (targetCurve a b).c₄ ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
        (valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K (targetCurve a b).Δ)) ^ 3 := by
  obtain ⟨i, f, x, y, s, a, b, hf, hx, hy, hnorm, hd, hm, hmt, hell, hnon, hc, hv⟩ :=
    intrinsicThreeBasis_exists_minimal_nodal_step W h2 h3 hΔ P Q h
  refine ⟨i, x, y, s, a, b, hnorm, ?_, hd, hm, hmt, hell, hnon, hc, hv⟩
  exact integralTangentNormalizedSection_readback_marked W x s y a b hnorm f hx hy
    ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection P Q i).val hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_exists_aligned_minimal_nodal_step

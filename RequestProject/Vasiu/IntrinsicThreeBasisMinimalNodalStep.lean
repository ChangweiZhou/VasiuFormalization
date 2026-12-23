import RequestProject.Vasiu.IntrinsicThreeBasisNodalNormalization
import RequestProject.Vasiu.NativeIntegralUnitCFourMinimal

/-! One actual coefficient-level nodal step from the original full basis.
The target equation is integral, generically elliptic, and natively minimal;
its discriminant remains nonunit and has one-third the source order. No
cyclic quotient, transported full basis, or iteration is asserted here. -/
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

theorem intrinsicThreeBasis_exists_minimal_nodal_step
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hΔ : ¬ IsUnit W.Δ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ (i : Fin 4) (f : AffineCoordinateRing (W.baseChange K) →ₐ[K] K)
      (x y s a b : R),
      affineAlgSection (W.baseChange K) f =
        ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection P Q i).val ∧
      algebraMap R K x = f (affineX (W.baseChange K)) ∧
      algebraMap R K y = f (affineY (W.baseChange K)) ∧
      integralTangentChange x s y • W = sourceCurve a b ∧
      (sourceCurve a b).Δ = W.Δ ∧
      IsMinimal R ((sourceCurve a b).baseChange K) ∧
      IsMinimal R ((targetCurve a b).baseChange K) ∧
      ((targetCurve a b).baseChange K).IsElliptic ∧
      ¬ IsUnit (targetCurve a b).Δ ∧ IsUnit (targetCurve a b).c₄ ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
        (valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K (targetCurve a b).Δ)) ^ 3 := by
  obtain ⟨i, f, x, y, s, a, b, hf, hx, hy, hnorm, hd, _, hmin, hb, _, hunit, hc, hv⟩ :=
    intrinsicThreeBasis_exists_nodal_normalization W h2 h3 hΔ P Q h
  have hW : W.Δ ≠ 0 := by
    intro hz
    have hn := (W.baseChange K).isUnit_Δ.ne_zero
    apply hn
    erw [WeierstrassCurve.map_Δ]; rw [hz, map_zero]
  have hb0 : b ≠ 0 := by
    intro hz
    apply hW
    rw [← hd, source_discriminant, hz, zero_pow (by decide), zero_mul]
  have ht0 : (targetCurve a b).Δ ≠ 0 := by
    rw [target_discriminant]
    exact mul_ne_zero hb0 (pow_ne_zero 3 hunit.ne_zero)
  have hell : ((targetCurve a b).baseChange K).IsElliptic := by
    apply ((targetCurve a b).baseChange K).isElliptic_iff.mpr
    apply isUnit_iff_ne_zero.mpr
    erw [WeierstrassCurve.map_Δ]
    intro hz
    apply ht0
    apply IsFractionRing.injective R K
    simpa only [map_zero] using! hz
  have hnon : ¬ IsUnit (targetCurve a b).Δ := by
    rw [target_discriminant]
    intro hu
    have hbu := (IsUnit.mul_iff.mp hu).1
    exact (IsLocalRing.notMem_maximalIdeal.mpr hbu) hb
  exact ⟨i, f, x, y, s, a, b, hf, hx, hy, hnorm, hd, hmin,
    nativeIntegral_unit_cFour_isMinimal (targetCurve a b) hc, hell, hnon, hc, hv⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_exists_minimal_nodal_step

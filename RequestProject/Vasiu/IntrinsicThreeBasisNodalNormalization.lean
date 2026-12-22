import RequestProject.Vasiu.IntrinsicThreeBasisNativeSingularPoint
import RequestProject.Vasiu.NativeSingularThreeTorsionNodalNormalization

/-! The original intrinsic full three-basis selects the singular-reducing
point and produces an integral u=1 Deuring normalization in the non-good
residue branch. The coefficient target has the stated valuation relation;
no unproved quotient or repeated tower property is asserted. -/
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
local instance basisNodalNormalizationDecidableEq : DecidableEq K := Classical.decEq K

theorem intrinsicThreeBasis_exists_nodal_normalization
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
      (sourceCurve a b).Δ = W.Δ ∧ (sourceCurve a b).c₄ = W.c₄ ∧
      IsMinimal R ((sourceCurve a b).baseChange K) ∧
      b ∈ IsLocalRing.maximalIdeal R ∧ IsUnit a ∧
      IsUnit (a ^ 3 - 27 * b) ∧ IsUnit (targetCurve a b).c₄ ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
        (valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K (targetCurve a b).Δ)) ^ 3 := by
  have hc : IsUnit W.c₄ :=
    (nativeMinimal_fullThreeBasis_discriminant_or_cFour_unit W h2 h3 P Q h).resolve_left hΔ
  obtain ⟨i, f, x, y, hP, hf, hx, hy, ht, he, hsing⟩ :=
    intrinsicThreeBasis_exists_native_singular_residue_point W h2 h3 hΔ P Q h
  obtain ⟨s, a, b, hnorm, hd, hc', hm, hb, ha, hunit, htunit, hv⟩ :=
    exists_nodal_normalization_of_singular_threeTorsion W hc x y hP ht he hsing
  exact ⟨i, f, x, y, s, a, b, hf, hx, hy, hnorm, hd, hc', hm, hb, ha, hunit, htunit, hv⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_exists_nodal_normalization

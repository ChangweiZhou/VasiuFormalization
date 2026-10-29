import RequestProject.Vasiu.IntrinsicThreeBasisIntegralFactorization
import RequestProject.Vasiu.NativeMinimalSplitThreeDivisionAdditiveExclusion

/-! Literal full intrinsic three-basis excludes simultaneous cuspidal
coefficient reduction for a native minimal short equation. Splitting and
integral point data are produced, not assumed. Multiplicative reduction is
not excluded, and no good-reduction theorem is claimed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM
open WeierstrassCubic
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem nativeMinimal_fullThreeBasis_not_cuspidal
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ¬ (W.a₄ ∈ IsLocalRing.maximalIdeal R ∧ W.a₆ ∈ IsLocalRing.maximalIdeal R) := by
  obtain ⟨f, xs, ys, hf, hx, hy, he, hi, hs⟩ :=
    intrinsicThreeBasis_integral_factorization W h3 P Q h
  exact nativeMinimal_split_threeDivision_not_cuspidal W
    (W.baseChange K).isUnit_Δ.ne_zero h2 h3 xs ys hs he

end VasiuICM
#print axioms VasiuICM.nativeMinimal_fullThreeBasis_not_cuspidal

import RequestProject.Vasiu.IntrinsicThreeBasisIntegralFactorization
import RequestProject.Vasiu.NativeMinimalSplitThreeDivisionResidueCriterion

/-! The literal full intrinsic three-basis forces Delta or c4 to be a unit.
The nodal branch is retained; this is not a good-reduction assertion. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM
open WeierstrassCubic
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem nativeMinimal_fullThreeBasis_discriminant_or_cFour_unit
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    IsUnit W.Δ ∨ IsUnit W.c₄ := by
  obtain ⟨f, xs, ys, hf, hx, hy, he, hi, hs⟩ :=
    intrinsicThreeBasis_integral_factorization W h3 P Q h
  exact nativeMinimal_split_threeDivision_discriminant_or_cFour_unit W
    (W.baseChange K).isUnit_Δ.ne_zero h2 h3 xs ys hs he

end VasiuICM
#print axioms VasiuICM.nativeMinimal_fullThreeBasis_discriminant_or_cFour_unit

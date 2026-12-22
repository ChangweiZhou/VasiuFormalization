import RequestProject.Vasiu.NativeMinimalFullThreeBasisResidueCriterion
import RequestProject.Vasiu.IntegralSplitThreeDivisionSingularSelection

/-! The original full intrinsic three-basis selects one of its actual four
marked affine sections whose integral coordinates have singular residue.
No splitting or smooth-specialization premise is added. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicThreeBasis_exists_singular_residue_section
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hΔ : ¬ IsUnit W.Δ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ (i : Fin 4) (f : AffineCoordinateRing (W.baseChange K) →ₐ[K] K) (x y : R),
      affineAlgSection (W.baseChange K) f =
        ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection P Q i).val ∧
      algebraMap R K x = f (affineX (W.baseChange K)) ∧
      algebraMap R K y = f (affineY (W.baseChange K)) ∧
      W.toAffine.Equation x y ∧
      (W.map (IsLocalRing.residue R)).toAffine.Equation
        (IsLocalRing.residue R x) (IsLocalRing.residue R y) ∧
      ¬ (W.map (IsLocalRing.residue R)).toAffine.Nonsingular
        (IsLocalRing.residue R x) (IsLocalRing.residue R y) := by
  have hc : IsUnit W.c₄ :=
    (nativeMinimal_fullThreeBasis_discriminant_or_cFour_unit W h2 h3 P Q h).resolve_left hΔ
  obtain ⟨f, xs, ys, hf, hx, hy, he, _, hs⟩ :=
    intrinsicThreeBasis_integral_factorization W h3 P Q h
  obtain ⟨i, hie, his⟩ :=
    SplitThreeDivisionSingularPointSelection.exists_singular_residue_listed_point
      W h2 h3 hΔ hc xs ys hs he
  exact ⟨i, f i, xs i, ys i, hf i, hx i, hy i, he i, hie, his⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_exists_singular_residue_section

import RequestProject.Vasiu.IntrinsicThreeBasisSingularResidueSelection
import RequestProject.Vasiu.NativeShortThreeDivisionConverse

/-! A native nonzero three-torsion point with singular residue is produced
from the original full intrinsic basis and the actual nonsmooth residue branch.
The affine section label is retained. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
open WeierstrassCurve Polynomial
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
local instance basisNativeSingularDecidableEq : DecidableEq K := Classical.decEq K

theorem intrinsicThreeBasis_exists_native_singular_residue_point
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hΔ : ¬ IsUnit W.Δ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ (i : Fin 4) (f : AffineCoordinateRing (W.baseChange K) →ₐ[K] K) (x y : R)
      (hP : (W.baseChange K).toAffine.Nonsingular (algebraMap R K x) (algebraMap R K y)),
      affineAlgSection (W.baseChange K) f =
        ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection P Q i).val ∧
      algebraMap R K x = f (affineX (W.baseChange K)) ∧
      algebraMap R K y = f (affineY (W.baseChange K)) ∧
      3 • Affine.Point.some _ _ hP = 0 ∧
      (W.map (IsLocalRing.residue R)).toAffine.Equation
        (IsLocalRing.residue R x) (IsLocalRing.residue R y) ∧
      ¬ (W.map (IsLocalRing.residue R)).toAffine.Nonsingular
        (IsLocalRing.residue R x) (IsLocalRing.residue R y) := by
  letI : (W.baseChange K).IsShortNF := by
    constructor <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map,
      W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  have hc : IsUnit W.c₄ :=
    (nativeMinimal_fullThreeBasis_discriminant_or_cFour_unit W h2 h3 P Q h).resolve_left hΔ
  obtain ⟨f, xs, ys, hf, hx, hy, he, _, hs⟩ :=
    intrinsicThreeBasis_integral_factorization W h3 P Q h
  obtain ⟨i, hie, his⟩ :=
    SplitThreeDivisionSingularPointSelection.exists_singular_residue_listed_point
      W h2 h3 hΔ hc xs ys hs he
  have heK : (W.baseChange K).toAffine.Equation
      (algebraMap R K (xs i)) (algebraMap R K (ys i)) := by
    have hm := congrArg (algebraMap R K) ((Affine.equation_iff _ _).mp (he i))
    apply (Affine.equation_iff _ _).mpr
    simpa only [map_add, map_mul, map_pow, WeierstrassCurve.baseChange,
      WeierstrassCurve.map] using hm
  have hP := (Affine.equation_iff_nonsingular).mp heK
  have hr : W.Ψ₃.eval (xs i) = 0 := by
    have hz : (∏ j : Fin 4, (xs i - xs j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [hs, eval_mul, eval_C, eval_prod, eval_sub, eval_X, hz, mul_zero]
  have hrK : (W.baseChange K).Ψ₃.eval (algebraMap R K (xs i)) = 0 := by
    have hm := congrArg (algebraMap R K) hr
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Ψ₃,
      Polynomial.eval_map, Polynomial.eval₂_at_apply, map_zero] using hm
  have h2K : (2 : K) ≠ 0 := by
    have hm : algebraMap R K (2 : R) = (2 : K) := map_natCast (algebraMap R K) 2
    simpa only [hm] using! (h2.map (algebraMap R K)).ne_zero
  have ht := nativeShortThreeDivision_three_smul_eq_zero (W.baseChange K) h2K hP hrK
  exact ⟨i, f i, xs i, ys i, hP, hf i, hx i, hy i, ht, hie, his⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_exists_native_singular_residue_point

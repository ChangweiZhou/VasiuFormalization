import RequestProject.Vasiu.StandardModularIntrinsicLevelThreeSectionDefinitions
import RequestProject.Vasiu.WeierstrassCubicAffineSectionTangent

/-! # The verified level-three table acts by actual projective sections

This binds the existing coefficient-ring chord identities to the actual
constructed scheme addition. No new addition table or field-point
comparison is used.
-/
noncomputable section
namespace VasiuICM.StandardModularFineLevelThreeScheme
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

local instance : universalCurve.IsElliptic := universalCurve_isElliptic
local instance : DistribMulAction CoordinateRing CoordinateRing :=
  (Semiring.toModule : Module CoordinateRing CoordinateRing).toDistribMulAction

private theorem addAffIdx_affine_same_first :
    ∀ i j k : Fin 4 × Bool, i.1 = j.1 → addAffIdx i j = Sum.inr k → i = j := by
  decide

private theorem universalProjectiveSection_opposite (i j : Fin 4 × Bool)
    (hs : IsChordSum i j (Sum.inl ())) :
    affineAlgSectionPair universalCurve (universalSectionAlg i) (universalSectionAlg j) ≫
      projectiveAddition universalCurve = yOriginSection universalCurve := by
  simp only [IsChordSum] at hs
  apply affineAlgSection_add_opposite universalCurve
  · simpa only [universalSectionAlg_X] using! hs.1.symm
  · simp only [universalSectionAlg_X, universalSectionAlg_Y]
    change secY j = -secY i - a1 * secX i - a3
    linear_combination hs.2

set_option maxHeartbeats 800000 in
private theorem universalProjectiveSection_double (i k : Fin 4 × Bool)
    (hs : IsChordSum i i (Sum.inr k)) :
    affineAlgSectionPair universalCurve (universalSectionAlg i) (universalSectionAlg i) ≫
      projectiveAddition universalCurve = affineAlgSection universalCurve (universalSectionAlg k) := by
  simp only [IsChordSum, slopeDen_eq rfl, slopeNum_eq rfl] at hs
  apply affineAlgSection_double_tangent universalCurve
  · simpa only [universalSectionAlg_X, universalSectionAlg_Y,
      slopeDen_eq (i := i) (j := i) rfl] using! slopeDen_isUnit i i
  · simp only [universalSectionAlg_X, universalSectionAlg_Y]
    simpa only [universalCurve, mul_zero, zero_mul, add_zero, two_mul, add_assoc] using! hs.1
  · simp only [universalSectionAlg_X, universalSectionAlg_Y]
    simpa only [universalCurve, mul_zero, zero_mul, add_zero, neg_mul] using! hs.2

set_option maxHeartbeats 800000 in
private theorem universalProjectiveSection_secant (i j k : Fin 4 × Bool)
    (hij : i.1 ≠ j.1) (hs : IsChordSum i j (Sum.inr k)) :
    affineAlgSectionPair universalCurve (universalSectionAlg i) (universalSectionAlg j) ≫
      projectiveAddition universalCurve = affineAlgSection universalCurve (universalSectionAlg k) := by
  simp only [IsChordSum, slopeDen_ne hij, slopeNum_ne hij] at hs
  apply affineAlgSection_add_secant universalCurve
  · rw [universalSectionAlg_X, universalSectionAlg_X]
    exact xc_sub_isUnit hij
  · simp only [universalSectionAlg_X, universalSectionAlg_Y]
    simp only [universalCurve, add_zero]
    linear_combination hs.1
  · simp only [universalSectionAlg_X, universalSectionAlg_Y]
    simp only [universalCurve]
    linear_combination -hs.2

/-- Every affine entry of the already proved table is the actual scheme sum. -/
theorem universalProjectiveSection_affine_add (i j : Fin 4 × Bool) :
    affineAlgSectionPair universalCurve (universalSectionAlg i) (universalSectionAlg j) ≫
      projectiveAddition universalCurve = universalProjectiveSection (addAffIdx i j) := by
  have hs := addAffIdx_spec i j
  cases hk : addAffIdx i j with
  | inl u =>
    cases u
    exact universalProjectiveSection_opposite i j (by simpa only [hk] using! hs)
  | inr k =>
    by_cases hij : i.1 = j.1
    · have he := addAffIdx_affine_same_first i j k hij hk
      subst j
      exact universalProjectiveSection_double i k (by simpa only [hk] using! hs)
    · exact universalProjectiveSection_secant i j k hij (by simpa only [hk] using! hs)

/-- The index addition is respected as an equality of actual scheme maps. -/
theorem universalProjectiveSection_add (i j : SecIdx) :
    universalProjectiveSectionPair i j ≫ projectiveAddition universalCurve =
      universalProjectiveSection (i + j) := by
  cases i with
  | inl u =>
    cases u
    have hp : universalProjectiveSectionPair (Sum.inl ()) j =
        universalProjectiveSection j ≫ leftOriginPair universalCurve := by
      apply pullback.hom_ext
      · simp only [universalProjectiveSectionPair, pullback.lift_fst, Category.assoc,
          leftOriginPair_fst, universalProjectiveSection_over_assoc, Category.id_comp]
        rfl
      · simp only [universalProjectiveSectionPair, pullback.lift_snd, Category.assoc,
          leftOriginPair_snd, Category.comp_id]
    rw [hp, Category.assoc, leftOriginPair_addition]
    rfl
  | inr i =>
    cases j with
    | inl u =>
      cases u
      have hp : universalProjectiveSectionPair (Sum.inr i) (Sum.inl ()) =
          universalProjectiveSection (Sum.inr i) ≫ rightOriginPair universalCurve := by
        apply pullback.hom_ext
        · simp only [universalProjectiveSectionPair, pullback.lift_fst, Category.assoc,
            rightOriginPair_fst, Category.comp_id]
        · simp only [universalProjectiveSectionPair, pullback.lift_snd, Category.assoc,
            rightOriginPair_snd, universalProjectiveSection_over_assoc, Category.id_comp]
          rfl
      rw [hp, Category.assoc, rightOriginPair_addition]
      rfl
    | inr j =>
      exact universalProjectiveSection_affine_add i j

end VasiuICM.StandardModularFineLevelThreeScheme

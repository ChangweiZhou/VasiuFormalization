import RequestProject.Vasiu.NativeMinimalSplitThreeDivisionAdditiveExclusion
import RequestProject.Vasiu.WeierstrassSingularShortNormalForms

/-! The precise residue criterion obtained from additive-coefficient exclusion:
Delta and c4 cannot both vanish in the residue field. This gives the disjunction
Delta unit or c4 unit, not good reduction: the nodal case remains possible.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open WeierstrassCurve Polynomial
open WeierstrassSingularShortNormalForms
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

 theorem nativeMinimal_split_threeDivision_residue_not_both_zero
    (W : WeierstrassCurve R) [W.IsShortNF]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (hΔ : (W.baseChange K).Δ ≠ 0) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (xs ys : Fin 4 → R)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hy : ∀ i, W.toAffine.Equation (xs i) (ys i)) :
    ¬ (IsLocalRing.residue R W.Δ = 0 ∧ IsLocalRing.residue R W.c₄ = 0) := by
  rintro ⟨hd, hc⟩
  let f := IsLocalRing.residue R
  letI : (W.map f).IsShortNF := by
    constructor <;> simp [WeierstrassCurve.map, W.a₁_of_isShortNF,
      W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  have h2f : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using! (h2.map f).ne_zero
  have h3f : (3 : IsLocalRing.ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using! (h3.map f).ne_zero
  have he : W.map f = cusp := short_eq_cusp (W.map f) h2f h3f
    (by simpa only [map_Δ] using! hd) (by simpa only [map_c₄] using! hc)
  have ha : IsLocalRing.residue R W.a₄ = 0 :=
    congrArg WeierstrassCurve.a₄ he
  have hb : IsLocalRing.residue R W.a₆ = 0 :=
    congrArg WeierstrassCurve.a₆ he
  exact nativeMinimal_split_threeDivision_not_cuspidal W hΔ h2 h3 xs ys hs hy
    ⟨(IsLocalRing.residue_eq_zero_iff W.a₄).mp ha,
      (IsLocalRing.residue_eq_zero_iff W.a₆).mp hb⟩

/-- Literal integral discriminant/c4 unit disjunction; multiplicative reduction
has not been excluded by this theorem. -/
theorem nativeMinimal_split_threeDivision_discriminant_or_cFour_unit
    (W : WeierstrassCurve R) [W.IsShortNF]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (hΔ : (W.baseChange K).Δ ≠ 0) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (xs ys : Fin 4 → R)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hy : ∀ i, W.toAffine.Equation (xs i) (ys i)) : IsUnit W.Δ ∨ IsUnit W.c₄ := by
  classical
  by_cases hd : IsUnit W.Δ
  · exact Or.inl hd
  · right
    by_contra hc
    have hdm : W.Δ ∈ IsLocalRing.maximalIdeal R := by
      simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using! hd
    have hcm : W.c₄ ∈ IsLocalRing.maximalIdeal R := by
      simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using! hc
    exact nativeMinimal_split_threeDivision_residue_not_both_zero W hΔ h2 h3 xs ys hs hy
      ⟨(IsLocalRing.residue_eq_zero_iff W.Δ).mpr hdm,
        (IsLocalRing.residue_eq_zero_iff W.c₄).mpr hcm⟩

end VasiuICM
#print axioms VasiuICM.nativeMinimal_split_threeDivision_residue_not_both_zero
#print axioms VasiuICM.nativeMinimal_split_threeDivision_discriminant_or_cFour_unit

import RequestProject.Vasiu.StandardModularIntegralLevelTwentySeven

/-!
# The fibres of `Y(27)`

Iteration 3, track B (`docs/ITERATION_03_LOG.md`): the fibrewise modular interpretation of the
level-27 cover `StandardModularIntegralLevelTwentySeven.LevelTwentySeven`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm StandardModularIntegralLevelThree UniformTrisection TripleFormula
open WeierstrassCurve WeierstrassCurve.Affine

/-! ## The fibres of `Y(27)` -/

section Fibre27

variable {R : Type} [CommRing R]

local notation "A" => CoordinateRing R
local notation "L9" => LevelNine R
local notation "ι" => algebraMap A (LevelNine R)

variable {F : Type} [Field F] [DecidableEq F]

theorem fieldParams_a1 (φ : A →+* F) : (fieldParams R φ).a1 = φ (a1Coord R) := by
  simp [FieldParams.a1, fieldParams, a1Coord_formula]

theorem fieldParams_a3 (φ : A →+* F) : (fieldParams R φ).a3 = φ (a3Coord R) := by
  have := congrArg WeierstrassCurve.a₃ (curve_map R φ)
  simp only [WeierstrassCurve.map_a₃, universalCurve, FieldParams.curve_a₃] at this
  exact this.symm

/-- **Fibrewise modular interpretation at level 27.**  At every field-valued point `ψ` of
`Y(27)` (lying over the point `ψ₉` of `Y(9)`), there are points `P₂₇`, `Q₂₇` of the fibre curve
with `3P₂₇ = P₉`, `3Q₂₇ = Q₉`, independent of order `27`. -/
theorem fibre_levelTwentySeven (ψ : LevelTwentySeven R →+* F) :
    ∃ P Q : (fieldParams R ((ψ.comp (algebraMap L9 (LevelTwentySeven R))).comp ι)).curve.toAffine.Point,
      (3 : ℕ) • P = (rootsP R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).point ∧
      (3 : ℕ) • Q = (rootsQ R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).point ∧
      IndepOfOrder 27 P Q := by
  have hl : (ψ.comp (algebraMap L9 (LevelTwentySeven R))) (lamU R) ≠ 0 :=
    ((lamU_isUnit R).map _).ne_zero
  have h3 : (3 : F) ≠ 0 := by
    have := ((three_isUnit9 R).map (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).ne_zero
    rwa [map_ofNat] at this
  have hA3u := ((alN_cube_sub_one_isUnit R).map (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).ne_zero
  simp only [map_sub, map_pow, map_one] at hA3u
  have hA3 := congrArg (ψ.comp (algebraMap L9 (LevelTwentySeven R))) (lamU_a3 R)
  simp only [map_sub, map_pow, map_one, map_mul] at hA3
  obtain ⟨P', Q', eP, eQ⟩ := fibre_trisect2 ψ h3 hl
    (a1 := (fieldParams R ((ψ.comp (algebraMap L9 (LevelTwentySeven R))).comp ι)).a1)
    (a3 := (fieldParams R ((ψ.comp (algebraMap L9 (LevelTwentySeven R))).comp ι)).a3)
    (by
      rw [fieldParams_a1]
      simp only [lamU, alN, RingHom.comp_apply, map_mul, map_ofNat]; ring)
    (by rw [fieldParams_a3]; exact hA3)
    hA3u (wN_rel R)
    (by simp only [XRP, map_mul, map_pow]; rw [map_xP9]; rfl)
    (by simp only [YRP, map_mul, map_pow]; rw [map_yP9]; rfl)
    (by simp only [XRQ, map_mul, map_pow]; rw [map_xQ9]; rfl)
    (by simp only [YRQ, map_mul, map_pow]; rw [map_yQ9]; rfl)
    (rootsP R _).nonsingular
    (D_ne_zero_of_indep _ (rootsP R _).nonsingular fun m hm =>
      ((fibre_levelNine R _).2.2 m 0 (by rw [zero_smul, add_zero]; exact hm)).1)
    (rootsQ R _).nonsingular
    (D_ne_zero_of_indep _ (rootsQ R _).nonsingular fun n hn =>
      ((fibre_levelNine R _).2.2 0 n (by rw [zero_smul, zero_add]; exact hn)).2)
  refine ⟨P', Q', eP, eQ, ?_⟩
  have h9 : IndepOfOrder (3 ^ (1 + 1)) (rootsP R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).point
      (rootsQ R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).point := fun m n h => by
    have := (fibre_levelNine R _).2.2 m n h
    norm_num; exact this
  have := IndepOfOrder.lift h9
    (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact eP)
    (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact eQ)
  norm_num at this
  exact this

end Fibre27

end StandardModularLevelNine
end VasiuICM

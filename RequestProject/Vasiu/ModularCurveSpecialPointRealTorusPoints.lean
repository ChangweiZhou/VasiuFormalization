import RequestProject.Vasiu.ModularCurveSpecialPointComplexStructure
import RequestProject.Vasiu.ModularCurveSpecialPointTorusPoints

/-!
# The real points of the special-point CM torus are `ℂˣ`

`ModularCurveSpecialPointComplexStructure` identifies the commutant of the
witness of a represented modular special Hodge point, over `ℝ`, with a copy of
`ℂ` acting on the real plane.  `ModularCurveSpecialPointTorusPoints` shows that
on rational points the CM torus of the point is the unit group of its CM field.

This module records the corresponding statement over `ℝ`: the group of
`ℝ`-points of the CM torus at a special point is canonically `ℂˣ`, so the torus
is a real form of the Deligne torus `Res_{ℂ/ℝ} 𝔾ₘ` on points.  In particular the
Hodge complex structure of the point, which is `±I₀` by
`hodgeMatrix_eq_complexUnit_or_neg`, is the image of `±i`.
-/

namespace VasiuICM

namespace ModularCurveSpecialComplexStructure

open ModularCurveShimura ModularCurveSpecialCentralizer

/-- The identification of the `ℝ`-points of represented `GL₂/ℚ` with `GL₂(ℝ)`. -/
noncomputable abbrev realPointsEquiv :
    RationalMatrixCentralizer.ambientGroup.Points ℝ ≃*
      Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ

variable (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)

/-- **`ℂˣ` acts as real points of `GL₂`.**  A nonzero complex number is sent to
the real point of `GL₂` given by its action on the real plane through the
complex structure of the special point. -/
noncomputable def unitsToRealPoints :
    ℂˣ →* RationalMatrixCentralizer.ambientGroup.Points ℝ :=
  (realPointsEquiv.symm : Matrix.GeneralLinearGroup (Fin 2) ℝ →*
      RationalMatrixCentralizer.ambientGroup.Points ℝ).comp
    (Units.map (complexAlgHom J hJ).toRingHom.toMonoidHom)

@[simp]
theorem unitsToRealPoints_matrix (z : ℂˣ) :
    (realPointsEquiv (unitsToRealPoints J hJ z) : Matrix (Fin 2) (Fin 2) ℝ) =
      complexAlgHom J hJ z := by
  simp [unitsToRealPoints]

theorem unitsToRealPoints_injective : Function.Injective (unitsToRealPoints J hJ) := by
  intro z w hzw
  have h : complexAlgHom J hJ z = complexAlgHom J hJ w := by
    rw [← unitsToRealPoints_matrix J hJ z, ← unitsToRealPoints_matrix J hJ w, hzw]
  exact Units.ext (complexAlgHom_injective J hJ h)

theorem unitsToRealPoints_mem (z : ℂˣ) :
    unitsToRealPoints J hJ z ∈ (closedSubgroup J hJ).points ℝ := by
  have hmem : complexAlgHom J hJ z ∈ Set.range (complexAlgHom J hJ) := ⟨_, rfl⟩
  rw [complexAlgHom_range] at hmem
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  rw [show (witnessMatrix J hJ).map (algebraMap ℚ ℝ) = realWitness J hJ from rfl,
    unitsToRealPoints_matrix]
  exact hmem

/-- **The image is the whole real torus.**  Every real point of the CM torus at
a special point is the action of a nonzero complex number. -/
theorem unitsToRealPoints_range :
    (unitsToRealPoints J hJ).range = (closedSubgroup J hJ).points ℝ := by
  apply le_antisymm
  · rintro g ⟨z, rfl⟩
    exact unitsToRealPoints_mem J hJ z
  · intro g hg
    rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes,
      show (witnessMatrix J hJ).map (algebraMap ℚ ℝ) = realWitness J hJ from rfl] at hg
    have hmem : (realPointsEquiv g : Matrix (Fin 2) (Fin 2) ℝ) ∈
        Set.range (complexAlgHom J hJ) := by
      rw [complexAlgHom_range]; exact hg
    obtain ⟨z, hz⟩ := hmem
    have hne : z ≠ 0 := by
      intro h
      rw [h, map_zero] at hz
      have hunit : IsUnit (0 : Matrix (Fin 2) (Fin 2) ℝ) := hz ▸ (realPointsEquiv g).isUnit
      rw [isUnit_zero_iff] at hunit
      exact zero_ne_one hunit
    refine ⟨Units.mk0 z hne, ?_⟩
    apply realPointsEquiv.injective
    apply Units.ext
    rw [unitsToRealPoints_matrix]
    simpa using! hz

/-- **The real points of the CM torus of a special point form a copy of `ℂˣ`**:
the torus is a real form of the Deligne torus on points. -/
noncomputable def realPointsMulEquiv :
    ℂˣ ≃* (closedSubgroup J hJ).points ℝ :=
  (MonoidHom.ofInjective (unitsToRealPoints_injective J hJ)).trans
    (MulEquiv.subgroupCongr (unitsToRealPoints_range J hJ))

@[simp]
theorem realPointsMulEquiv_apply (z : ℂˣ) :
    (realPointsMulEquiv J hJ z : RationalMatrixCentralizer.ambientGroup.Points ℝ) =
      unitsToRealPoints J hJ z := by
  -- Mathlib v4.34: `simp` stops at the set-equality equivalence; it is the identity on values.
  simp [realPointsMulEquiv, MonoidHom.ofInjective, MulEquiv.subgroupCongr,
    Equiv.setCongr, Equiv.subtypeEquivProp, Equiv.subtypeEquiv]
  rfl

/-- **The Hodge structure of the point is a real point of its own CM torus.**
This is the factorization required of a special pair: the Hodge morphism of the
point lands in the real fibre of the torus constructed at that point. -/
theorem hodgeMatrix_mem_realPoints :
    realPointsEquiv.symm J.1 ∈ (closedSubgroup J hJ).points ℝ := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes,
    show (witnessMatrix J hJ).map (algebraMap ℚ ℝ) = realWitness J hJ from rfl,
    MulEquiv.apply_symm_apply]
  exact hodgeMatrix_commute J hJ

/-- The Hodge structure of a special point is the image of `i` or of `-i` under
the identification of the real torus with `ℂˣ`. -/
theorem hodgeMatrix_eq_realPointsMulEquiv :
    realPointsEquiv.symm J.1 = unitsToRealPoints J hJ (Units.mk0 Complex.I Complex.I_ne_zero) ∨
      realPointsEquiv.symm J.1 =
        unitsToRealPoints J hJ (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)) := by
  have hI : complexAlgHom J hJ Complex.I = complexUnit J hJ := by
    simp only [complexAlgHom, RealQuadraticMatrix.complexAlgHom_apply, complexUnit]
    simp
  rcases hodgeMatrix_eq_complexUnit_or_neg J hJ with h | h
  · left
    apply realPointsEquiv.injective
    apply Units.ext
    rw [MulEquiv.apply_symm_apply, unitsToRealPoints_matrix]
    simpa [hI] using! h
  · right
    apply realPointsEquiv.injective
    apply Units.ext
    rw [MulEquiv.apply_symm_apply, unitsToRealPoints_matrix]
    simpa [hI, map_neg] using! h

end ModularCurveSpecialComplexStructure

end VasiuICM

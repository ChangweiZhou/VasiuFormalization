import RequestProject.Vasiu.ModularCurveSpecialPointTorus

/-!
# The rational points of the special-point CM torus are the units of its CM field

`ModularCurveSpecialPointTorus` proves that, at a represented modular special
Hodge point `J`, the centralizer group scheme of the selected rational witness
is commutative of rank two, and that the quadratic CM field of the point acts
on the standard rational plane with image exactly the commutant of the witness.

This module closes the loop on the rational fibre: the group of `ℚ`-points of
that group scheme is *canonically* the unit group of the CM field.  Concretely
`unitsToPoints` sends a unit `x` of `SpecialQuadraticField J hJ` to the rational
point of `GL₂` given by the matrix `specialQuadraticFieldAlgHom J hJ x`, and

* `unitsToPoints_injective` — the map is injective;
* `unitsToPoints_range` — its image is exactly `(closedSubgroup J hJ).points ℚ`;
* `rationalPointsMulEquiv` — hence a group isomorphism
  `(SpecialQuadraticField J hJ)ˣ ≃* (closedSubgroup J hJ).points ℚ`.

So the torus constructed at an arbitrary special point really is the CM torus
`Res_{K/ℚ} 𝔾ₘ` of the point on rational points, not merely a commutative
rank-two closed subgroup of `GL₂`.
-/

namespace VasiuICM

namespace ModularCurveSpecialCentralizer

open ModularCurveShimura

/-- The identification of the `ℚ`-points of represented `GL₂` with `GL₂(ℚ)`. -/
noncomputable abbrev pointsEquiv :
    RationalMatrixCentralizer.ambientGroup.Points ℚ ≃*
      Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ

variable (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)

/-- **The CM field units act as rational points of `GL₂`.**  A unit of the
quadratic field of a special point is sent to the rational point of `GL₂` given
by its matrix action on the standard rational plane. -/
noncomputable def unitsToPoints :
    (SpecialQuadraticField J hJ)ˣ →*
      RationalMatrixCentralizer.ambientGroup.Points ℚ :=
  (pointsEquiv.symm : Matrix.GeneralLinearGroup (Fin 2) ℚ →*
      RationalMatrixCentralizer.ambientGroup.Points ℚ).comp
    (Units.map (specialQuadraticFieldAlgHom J hJ).toRingHom.toMonoidHom)

@[simp]
theorem unitsToPoints_matrix (x : (SpecialQuadraticField J hJ)ˣ) :
    (pointsEquiv (unitsToPoints J hJ x) : Matrix (Fin 2) (Fin 2) ℚ) =
      specialQuadraticFieldAlgHom J hJ x := by
  simp [unitsToPoints]

/-- The action of the CM field units on the standard plane is faithful. -/
theorem unitsToPoints_injective : Function.Injective (unitsToPoints J hJ) := by
  intro x y hxy
  have h : specialQuadraticFieldAlgHom J hJ x = specialQuadraticFieldAlgHom J hJ y := by
    rw [← unitsToPoints_matrix J hJ x, ← unitsToPoints_matrix J hJ y, hxy]
  exact Units.ext (specialQuadraticFieldAlgHom_injective J hJ h)

/-- Every CM-field unit lands in the centralizer subgroup. -/
theorem unitsToPoints_mem (x : (SpecialQuadraticField J hJ)ˣ) :
    unitsToPoints J hJ x ∈ (closedSubgroup J hJ).points ℚ := by
  have hmem : specialQuadraticFieldAlgHom J hJ x ∈
      Set.range (specialQuadraticFieldAlgHom J hJ) := ⟨_, rfl⟩
  rw [specialQuadraticFieldAlgHom_range] at hmem
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  have hmap : (witnessMatrix J hJ).map (algebraMap ℚ ℚ) = witnessMatrix J hJ := by
    ext i j; simp
  rw [hmap, unitsToPoints_matrix]
  exact hmem

/-- **The image is the whole rational torus.**  Every rational point of the
centralizer group scheme comes from a unit of the CM field. -/
theorem unitsToPoints_range :
    (unitsToPoints J hJ).range = (closedSubgroup J hJ).points ℚ := by
  apply le_antisymm
  · rintro g ⟨x, rfl⟩
    exact unitsToPoints_mem J hJ x
  · intro g hg
    rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes] at hg
    have hmap : (witnessMatrix J hJ).map (algebraMap ℚ ℚ) = witnessMatrix J hJ := by
      ext i j; simp
    rw [hmap] at hg
    have hmem : (pointsEquiv g : Matrix (Fin 2) (Fin 2) ℚ) ∈
        Set.range (specialQuadraticFieldAlgHom J hJ) := by
      rw [specialQuadraticFieldAlgHom_range]; exact hg
    obtain ⟨y, hy⟩ := hmem
    have hne : y ≠ 0 := by
      intro h
      rw [h, map_zero] at hy
      have hunit : IsUnit (0 : Matrix (Fin 2) (Fin 2) ℚ) := hy ▸ (pointsEquiv g).isUnit
      rw [isUnit_zero_iff] at hunit
      exact zero_ne_one hunit
    refine ⟨Units.mk0 y hne, ?_⟩
    apply pointsEquiv.injective
    apply Units.ext
    rw [unitsToPoints_matrix]
    simpa using! hy

/-- **The rational points of the CM torus of a special point are the units of
its CM field.** -/
noncomputable def rationalPointsMulEquiv :
    (SpecialQuadraticField J hJ)ˣ ≃* (closedSubgroup J hJ).points ℚ :=
  (MonoidHom.ofInjective (unitsToPoints_injective J hJ)).trans
    (MulEquiv.subgroupCongr (unitsToPoints_range J hJ))

@[simp]
theorem rationalPointsMulEquiv_apply (x : (SpecialQuadraticField J hJ)ˣ) :
    (rationalPointsMulEquiv J hJ x : RationalMatrixCentralizer.ambientGroup.Points ℚ) =
      unitsToPoints J hJ x := by
  -- Mathlib v4.34: `simp` stops at the set-equality equivalence; it is the identity on values.
  simp [rationalPointsMulEquiv, MonoidHom.ofInjective, MulEquiv.subgroupCongr,
    Equiv.setCongr, Equiv.subtypeEquivProp,
    Equiv.subtypeEquiv]
  rfl

end ModularCurveSpecialCentralizer

end VasiuICM

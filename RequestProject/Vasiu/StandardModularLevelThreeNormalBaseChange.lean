import RequestProject.Vasiu.StandardModularLevelThreeNormalCoordinates

/-!
# Base change of the actual level-three normalization

The scaling unit, admissible variable change, normalized elliptic curve and
marked coordinate commute with the existing coefficient-ring base-change map.
This is a statement about the original explicit family, with no new moduli
representation or comparison hypothesis.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

variable (R K : Type) [CommRing R] [CommRing K] [Algebra R K]

@[simp] theorem coordMap_bCoord : coordMap R K (bCoord R) = bCoord K := by
  rw [bCoord, coordMap_aff, affMap_bBase]
  rfl

@[simp] theorem coordMap_cCoord : coordMap R K (cCoord R) = cCoord K := by
  rw [cCoord, coordMap_aff, affMap_cBase]
  rfl

/-- The actual scaling unit is preserved by base change. -/
theorem map_normalizingUnit :
    Units.map (coordMap R K) (normalizingUnit R) = normalizingUnit K := by
  apply Units.ext
  apply (cCoord_isUnit K).mul_right_cancel
  change coordMap R K (normalizingUnit R) * cCoord K = _
  rw [← coordMap_cCoord R K, ← map_mul, normalizingUnit_mul_c,
    map_add, coordMap_bCoord, coordMap_cCoord, normalizingUnit_mul_c]

theorem map_normalizingChange :
    (normalizingChange R).map (coordMap R K) = normalizingChange K := by
  change WeierstrassCurve.VariableChange.mk
    (Units.map (coordMap R K) (normalizingUnit R))
    (coordMap R K 0) (coordMap R K 0) (coordMap R K 0) = _
  rw [map_normalizingUnit, map_zero]
  rfl

/-- The normalized family is the base change of the original normalization. -/
theorem map_normalCurve : (normalCurve R).map (coordMap R K) = normalCurve K := by
  rw [normalCurve, ← WeierstrassCurve.map_variableChange,
    map_normalizingChange, map_universalCurve]
  rfl

/-- The equal coordinates of the normalized second section are natural. -/
theorem map_normalSecondCoord :
    coordMap R K (normalSecondCoord R) = normalSecondCoord K := by
  simp only [normalSecondCoord, map_mul, map_pow, coordMap_cCoord]
  have h := congrArg (fun u : (CoordinateRing K)ˣ =>
    (↑(u⁻¹) : CoordinateRing K)) (map_normalizingUnit R K)
  change coordMap R K (↑((normalizingUnit R)⁻¹) : CoordinateRing R) =
    (↑((normalizingUnit K)⁻¹) : CoordinateRing K) at h
  rw [h]

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.map_normalCurve
#print axioms VasiuICM.StandardModularIntegralLevelThree.map_normalSecondCoord

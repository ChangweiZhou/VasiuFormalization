import RequestProject.External.FLT.LevelThreeNormalForm.NormalizationInvariance

/-!
# Base-change naturality of coordinate level-three normalization

Mapping the unique normalizing change along a ring homomorphism gives the
unique normalizing change of the mapped marked equation. Consequently both
the normalized equation and its ordered coordinate marking commute with
base change. No flatness or injectivity hypothesis is needed.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace VasiuFLT.ModularCurve

open WeierstrassCurve

variable {T U : Type u} [CommRing T] [CommRing U]

/-- The exact nondegeneracy hypothesis is preserved by every ring map. -/
theorem isUnit_three_mul_discriminant_map (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (f : T →+* U) :
    IsUnit ((3 : U) * (W.map f).Δ) := by
  simpa only [map_mul, map_ofNat, WeierstrassCurve.map_Δ] using! hu.map f

/-- Normalization commutes with arbitrary ring homomorphisms. -/
theorem normalizingChange_map (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (f : T →+* U) :
    (normalizingChange W hu D hD).map f =
      normalizingChange (W.map f) (isUnit_three_mul_discriminant_map W hu f)
        (D.map f) (hD.map f) := by
  apply normalizingChange_unique (W.map f)
    (isUnit_three_mul_discriminant_map W hu f) (D.map f) (hD.map f)
  rw [WeierstrassCurve.map_variableChange, ← LevelPData.map_variableChange]
  exact (normalizingChange_spec W hu D hD).map f

/-- The normalized Weierstrass equation commutes with base change. -/
theorem normalizedCurve_map (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (f : T →+* U) :
    (normalizedCurve W hu D hD).map f =
      normalizedCurve (W.map f) (isUnit_three_mul_discriminant_map W hu f)
        (D.map f) (hD.map f) := by
  unfold normalizedCurve
  rw [← WeierstrassCurve.map_variableChange, normalizingChange_map]

/-- All four normalized marked coordinates commute with base change. -/
theorem normalizedData_map (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (f : T →+* U) :
    (normalizedData W hu D hD).map f =
      normalizedData (W.map f) (isUnit_three_mul_discriminant_map W hu f)
        (D.map f) (hD.map f) := by
  unfold normalizedData
  rw [LevelPData.map_variableChange, normalizingChange_map]

end VasiuFLT.ModularCurve

#print axioms VasiuFLT.ModularCurve.normalizingChange_map
#print axioms VasiuFLT.ModularCurve.normalizedCurve_map
#print axioms VasiuFLT.ModularCurve.normalizedData_map

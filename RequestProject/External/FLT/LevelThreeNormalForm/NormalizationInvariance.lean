import RequestProject.External.FLT.LevelThreeNormalForm.CoordinateTransport

/-!
# Invariance of coordinate level-three normalization

The inverse-coordinate formulas define the same left action as Mathlib's
action on Weierstrass equations. Consequently the unique normalizing change
after an admissible change `C` is the original normalizing change times
`C⁻¹`. Both the normalized equation and its ordered marking are unchanged.

These statements concern globally presented equations and the six-field
coordinate level predicate. They assert neither descent for elliptic schemes
nor an identification with an intrinsic Drinfeld group-scheme predicate.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace VasiuFLT.ModularCurve

open WeierstrassCurve

variable {T : Type u} [CommRing T]

namespace LevelPData

@[simp] theorem variableChange_one (D : LevelPData T) :
    D.variableChange (1 : VariableChange T) = D := by
  ext <;> simp [variableChange, VariableChange.one_def]

/-- The later change is the left factor, just as in Mathlib's action on the
Weierstrass equation. -/
theorem variableChange_variableChange (D : LevelPData T)
    (C C' : VariableChange T) :
    (D.variableChange C).variableChange C' = D.variableChange (C' * C) := by
  ext <;> simp only [variableChange, VariableChange.mul_def, mul_inv, Units.val_mul]
  · linear_combination
      ((C'.u⁻¹ : Tˣ) : T) ^ 2 * C'.r * pow_mul_pow_eq_one 2 C.u.inv_mul
  · linear_combination
      ((C'.u⁻¹ : Tˣ) : T) ^ 3 * C'.s * ((C.u⁻¹ : Tˣ) : T) ^ 2 *
        (D.xP - C.r) * C.u.inv_mul +
      ((C'.u⁻¹ : Tˣ) : T) ^ 3 * (C'.t - C'.s * C'.r) *
        pow_mul_pow_eq_one 3 C.u.inv_mul
  · linear_combination
      ((C'.u⁻¹ : Tˣ) : T) ^ 2 * C'.r * pow_mul_pow_eq_one 2 C.u.inv_mul
  · linear_combination
      ((C'.u⁻¹ : Tˣ) : T) ^ 3 * C'.s * ((C.u⁻¹ : Tˣ) : T) ^ 2 *
        (D.xQ - C.r) * C.u.inv_mul +
      ((C'.u⁻¹ : Tˣ) : T) ^ 3 * (C'.t - C'.s * C'.r) *
        pow_mul_pow_eq_one 3 C.u.inv_mul

@[simp] theorem variableChange_inv_variableChange (D : LevelPData T)
    (C : VariableChange T) :
    (D.variableChange C).variableChange C⁻¹ = D := by
  rw [variableChange_variableChange, inv_mul_cancel, variableChange_one]

@[simp] theorem variableChange_variableChange_inv (D : LevelPData T)
    (C : VariableChange T) :
    (D.variableChange C⁻¹).variableChange C = D := by
  rw [variableChange_variableChange, mul_inv_cancel, variableChange_one]

end LevelPData

/-- The canonical normalizing change, selected from the proved unique
existence theorem rather than supplied as an input. -/
def normalizingChange (W : WeierstrassCurve T) (hu : IsUnit ((3 : T) * W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) : VariableChange T :=
  Classical.choose (hD.existsUnique_variableChange_isNormalForm_three W hu D)

theorem normalizingChange_spec (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) :
    IsNormalForm 3 (normalizingChange W hu D hD • W)
      (D.variableChange (normalizingChange W hu D hD)) :=
  (Classical.choose_spec
    (hD.existsUnique_variableChange_isNormalForm_three W hu D)).1

theorem normalizingChange_unique (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : VariableChange T)
    (hC : IsNormalForm 3 (C • W) (D.variableChange C)) :
    C = normalizingChange W hu D hD :=
  (Classical.choose_spec
    (hD.existsUnique_variableChange_isNormalForm_three W hu D)).2 C hC

/-- A normal form is already normalized by the identity change. -/
theorem normalizingChange_eq_one (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (hN : IsNormalForm 3 W D) :
    normalizingChange W hu D hD = 1 := by
  apply Eq.symm
  apply normalizingChange_unique W hu D hD 1
  simpa only [one_smul, LevelPData.variableChange_one] using! hN

/-- The normalized equation of a genuine coordinate-marked equation. -/
def normalizedCurve (W : WeierstrassCurve T) (hu : IsUnit ((3 : T) * W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) : WeierstrassCurve T :=
  normalizingChange W hu D hD • W

/-- The ordered marking on the normalized equation. -/
def normalizedData (W : WeierstrassCurve T) (hu : IsUnit ((3 : T) * W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) : LevelPData T :=
  D.variableChange (normalizingChange W hu D hD)

theorem normalized_isNormalForm (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) :
    IsNormalForm 3 (normalizedCurve W hu D hD) (normalizedData W hu D hD) :=
  normalizingChange_spec W hu D hD

theorem normalized_isLevelPStructure (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) :
    IsLevelPStructure (normalizedCurve W hu D hD) 3 (normalizedData W hu D hD) :=
  hD.variableChange_three (normalizingChange W hu D hD)

theorem normalized_isUnit_three_mul_discriminant (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) :
    IsUnit ((3 : T) * (normalizedCurve W hu D hD).Δ) :=
  isUnit_three_mul_discriminant_variableChange W hu (normalizingChange W hu D hD)

/-- Composing an initial admissible change with the subsequent normalizer
gives exactly the original normalizer. -/
theorem normalizingChange_variableChange_mul (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : VariableChange T) :
    normalizingChange (C • W)
        (isUnit_three_mul_discriminant_variableChange W hu C)
        (D.variableChange C) (hD.variableChange_three C) * C =
      normalizingChange W hu D hD := by
  apply normalizingChange_unique W hu D hD
  rw [mul_smul, ← LevelPData.variableChange_variableChange]
  exact normalizingChange_spec (C • W)
    (isUnit_three_mul_discriminant_variableChange W hu C)
    (D.variableChange C) (hD.variableChange_three C)

/-- The unique normalizer transforms by right multiplication with the
inverse of the initial admissible change. -/
theorem normalizingChange_variableChange (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : VariableChange T) :
    normalizingChange (C • W)
        (isUnit_three_mul_discriminant_variableChange W hu C)
        (D.variableChange C) (hD.variableChange_three C) =
      normalizingChange W hu D hD * C⁻¹ := by
  rw [← normalizingChange_variableChange_mul W hu D hD C, mul_inv_cancel_right]

/-- Changing the initial presentation leaves the normalized equation
literally equal, not merely isomorphic. -/
theorem normalizedCurve_variableChange (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : VariableChange T) :
    normalizedCurve (C • W)
        (isUnit_three_mul_discriminant_variableChange W hu C)
        (D.variableChange C) (hD.variableChange_three C) =
      normalizedCurve W hu D hD := by
  unfold normalizedCurve
  rw [← mul_smul, normalizingChange_variableChange_mul]

/-- The entire ordered marking is independent of the initial admissible
presentation, including both coordinates of both points. -/
theorem normalizedData_variableChange (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : VariableChange T) :
    normalizedData (C • W)
        (isUnit_three_mul_discriminant_variableChange W hu C)
        (D.variableChange C) (hD.variableChange_three C) =
      normalizedData W hu D hD := by
  unfold normalizedData
  rw [LevelPData.variableChange_variableChange, normalizingChange_variableChange_mul]

end VasiuFLT.ModularCurve

#print axioms VasiuFLT.ModularCurve.LevelPData.variableChange_variableChange
#print axioms VasiuFLT.ModularCurve.normalizingChange_variableChange
#print axioms VasiuFLT.ModularCurve.normalizedCurve_variableChange
#print axioms VasiuFLT.ModularCurve.normalizedData_variableChange

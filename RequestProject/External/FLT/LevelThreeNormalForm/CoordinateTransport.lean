import RequestProject.External.FLT.LevelThreeNormalForm.Normalization
import Mathlib.Tactic.NormNum

/-!
# Transport of genuine coordinate level-three structures

This records all six fields of the pinned coordinate predicate after an
admissible Weierstrass variable change. It concerns the coordinate predicate;
no identification with the intrinsic Drinfeld group-scheme predicate is
asserted. The division-polynomial covariance used below is ported, with
attribution, in `Normalization`.
-/

set_option autoImplicit false

universe u v

namespace VasiuFLT.ModularCurve

open WeierstrassCurve LevelNormalFormBody

variable {T : Type u} [CommRing T]

@[simp] theorem indepElt_three (W : WeierstrassCurve T) (x₀ x : T) :
    indepElt W 3 x₀ x = x - x₀ := by
  norm_num [indepElt, WeierstrassCurve.ΨSq_one, WeierstrassCurve.Φ_one]

theorem indepElt_variableChange_three (W : WeierstrassCurve T)
    (C : VariableChange T) (x₀ x : T) :
    indepElt (C • W) 3
      (((C.u⁻¹ : Tˣ) : T) ^ 2 * (x₀ - C.r))
      (((C.u⁻¹ : Tˣ) : T) ^ 2 * (x - C.r)) =
      ((C.u⁻¹ : Tˣ) : T) ^ 2 * indepElt W 3 x₀ x := by
  rw [indepElt_three, indepElt_three]
  ring

/-- Admissible variable changes preserve the full coordinate level-three
predicate, including both division and both independence conditions. -/
theorem IsLevelPStructure.variableChange_three {W : WeierstrassCurve T}
    {D : LevelPData T} (h : IsLevelPStructure W 3 D) (C : VariableChange T) :
    IsLevelPStructure (C • W) 3 (D.variableChange C) where
  equation_P := h.equation_P_variableChange C
  equation_Q := h.equation_Q_variableChange C
  preΨ_P := by
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three,
      LevelPData.variableChange_xP, eval_Ψ₃_variableChange]
    have hp : W.Ψ₃.eval D.xP = 0 := by
      have hp := h.preΨ_P
      rwa [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three] at hp
    rw [hp, mul_zero]
  preΨ_Q := by
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three,
      LevelPData.variableChange_xQ, eval_Ψ₃_variableChange]
    have hq : W.Ψ₃.eval D.xQ = 0 := by
      have hq := h.preΨ_Q
      rwa [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three] at hq
    rw [hq, mul_zero]
  isUnit_indepElt_PQ := by
    rw [LevelPData.variableChange_xP, LevelPData.variableChange_xQ,
      indepElt_variableChange_three]
    exact ((C.u⁻¹).isUnit.pow 2).mul h.isUnit_indepElt_PQ
  isUnit_indepElt_QP := by
    rw [LevelPData.variableChange_xP, LevelPData.variableChange_xQ,
      indepElt_variableChange_three]
    exact ((C.u⁻¹).isUnit.pow 2).mul h.isUnit_indepElt_QP

/-- The exact level-times-discriminant hypothesis is preserved. -/
theorem isUnit_three_mul_discriminant_variableChange (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (C : VariableChange T) :
    IsUnit ((3 : T) * (C • W).Δ) := by
  rw [WeierstrassCurve.variableChange_Δ, ← mul_assoc,
    mul_comm (3 : T), mul_assoc]
  exact ((C.u⁻¹).isUnit.pow 12).mul hu

/-- Coordinate changes commute with applying a ring homomorphism. -/
theorem LevelPData.map_variableChange {U : Type v} [CommRing U]
    (f : T →+* U) (D : LevelPData T) (C : VariableChange T) :
    (D.variableChange C).map f = (D.map f).variableChange (C.map f) := by
  ext <;>
    simp [LevelPData.map, LevelPData.variableChange,
      WeierstrassCurve.VariableChange.map, Units.coe_map_inv]

end VasiuFLT.ModularCurve

#print axioms VasiuFLT.ModularCurve.IsLevelPStructure.variableChange_three
#print axioms VasiuFLT.ModularCurve.isUnit_three_mul_discriminant_variableChange


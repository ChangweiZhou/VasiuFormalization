import RequestProject.Vasiu.StandardModularLevelThreeClassifyingMap

/-! # Genuine globally presented coordinate-marked level-three equations

The marking retains all four coordinates and all six fields of the coordinate
level predicate.  The admissible changes transport the equation and the entire
ordered marking.  Every nondegenerate normal parameter gives an actual object
of this type; no moduli comparison is supplied by a caller.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse

variable {T : Type*} [CommRing T]

/-- A globally presented elliptic equation with an ordered coordinate level-three
marking and the precise unit hypothesis used by normalization. -/
structure MarkedPresentation (T : Type*) [CommRing T] where
  curve : WeierstrassCurve T
  unit_condition : IsUnit ((3 : T) * curve.Δ)
  marking : LevelPData T
  isLevel : IsLevelPStructure curve 3 marking

namespace MarkedPresentation

@[ext] theorem ext {P Q : MarkedPresentation T}
    (hW : P.curve = Q.curve) (hD : P.marking = Q.marking) : P = Q := by
  cases P
  cases Q
  cases hW
  cases hD
  rfl

/-- The actual action on both the equation and all marking coordinates. -/
def variableChange (P : MarkedPresentation T) (C : WeierstrassCurve.VariableChange T) :
    MarkedPresentation T where
  curve := C • P.curve
  unit_condition := isUnit_three_mul_discriminant_variableChange P.curve P.unit_condition C
  marking := P.marking.variableChange C
  isLevel := P.isLevel.variableChange_three C

@[simp] theorem variableChange_one (P : MarkedPresentation T) :
    P.variableChange 1 = P := by
  apply ext
  · exact one_smul _ _
  · exact LevelPData.variableChange_one P.marking

theorem variableChange_variableChange (P : MarkedPresentation T)
    (C C' : WeierstrassCurve.VariableChange T) :
    (P.variableChange C).variableChange C' = P.variableChange (C' * C) := by
  apply ext
  · exact (mul_smul C' C P.curve).symm
  · exact LevelPData.variableChange_variableChange P.marking C C'

/-- The canonical normalized coefficients extracted from a genuine marking. -/
def parameters (P : MarkedPresentation T) : Parameters T :=
  classifyingParameters P.curve P.unit_condition P.marking P.isLevel

@[simp] theorem parameters_variableChange (P : MarkedPresentation T)
    (C : WeierstrassCurve.VariableChange T) :
    (P.variableChange C).parameters = P.parameters :=
  classifyingParameters_variableChange P.curve P.unit_condition P.marking P.isLevel C

end MarkedPresentation
end VasiuICM.StandardModularIntegralLevelThree

namespace VasiuICM.StandardModularLevelThreeNormalInverse.Parameters

open VasiuFLT.ModularCurve StandardModularIntegralLevelThree

variable {T : Type*} [CommRing T] (p : Parameters T)

/-- The ordered normal marking consists of `(0,0)` and `(d,d)`. -/
def marking : LevelPData T := ⟨0, 0, p.d, p.d⟩

/-- Both points, both three-division conditions, and both independence units
are proved from the parameter equations. -/
theorem marking_isLevelPStructure : IsLevelPStructure p.curve 3 p.marking where
  equation_P := p.curve_firstPoint
  equation_Q := p.curve_secondPoint
  preΨ_P := by
    change (p.curve.preΨ (3 : ℤ)).eval 0 = 0
    rw [WeierstrassCurve.preΨ_three, LevelNormalFormBody.eval_Ψ₃]
    simp [curve, WeierstrassCurve.b₈]
  preΨ_Q := by
    change (p.curve.preΨ (3 : ℤ)).eval p.d = 0
    rw [WeierstrassCurve.preΨ_three, LevelNormalFormBody.eval_Ψ₃]
    simp only [curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, zero_mul, mul_zero, add_zero, zero_add]
    have h := (equation_and_psi_of_relations p.a p.b p.d
      p.b_formula p.level_relation).2
    linear_combination h
  isUnit_indepElt_PQ := by
    simpa only [marking, indepElt_three, sub_zero] using! p.d_isUnit
  isUnit_indepElt_QP := by
    simpa only [marking, indepElt_three, zero_sub] using! p.d_isUnit.neg

theorem marking_isNormalForm : IsNormalForm 3 p.curve p.marking := by
  rw [isNormalForm_three]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem curve_three_mul_discriminant_isUnit : IsUnit ((3 : T) * p.curve.Δ) :=
  p.three_isUnit.mul ((WeierstrassCurve.isElliptic_iff p.curve).mp p.curve_isElliptic)

/-- A normal parameter yields an actual globally presented marked equation. -/
def presentation : MarkedPresentation T where
  curve := p.curve
  unit_condition := p.curve_three_mul_discriminant_isUnit
  marking := p.marking
  isLevel := p.marking_isLevelPStructure

end VasiuICM.StandardModularLevelThreeNormalInverse.Parameters

#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.marking_isLevelPStructure
#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.presentation

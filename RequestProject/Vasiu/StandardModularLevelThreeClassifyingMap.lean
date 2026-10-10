import RequestProject.Vasiu.StandardModularLevelThreeMarkedParameters
import RequestProject.External.FLT.LevelThreeNormalForm.NormalizationInvariance

/-! # The actual classifying map is independent of Weierstrass presentation

The normalized coefficients and the original-ring algebra map are constructed
from the actual coordinate marking. Admissible presentation changes leave
both exactly unchanged. This is the input for passing to presentation classes;
it does not substitute for descent of arbitrary elliptic schemes.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse
variable {T : Type*} [CommRing T]

def classifyingParameters (W : WeierstrassCurve T) (hu : IsUnit ((3 : T) * W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) : Parameters T :=
  markedNormalParameters (normalizedCurve W hu D hD) (normalizedData W hu D hD)
    (normalized_isLevelPStructure W hu D hD) (normalized_isNormalForm W hu D hD)
    (isUnit_of_mul_isUnit_right (normalized_isUnit_three_mul_discriminant W hu D hD))

@[simp] theorem classifyingParameters_a (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T) (hD : IsLevelPStructure W 3 D) :
    (classifyingParameters W hu D hD).a = (normalizedCurve W hu D hD).a₁ := rfl

@[simp] theorem classifyingParameters_b (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T) (hD : IsLevelPStructure W 3 D) :
    (classifyingParameters W hu D hD).b = (normalizedCurve W hu D hD).a₃ := rfl

@[simp] theorem classifyingParameters_d (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T) (hD : IsLevelPStructure W 3 D) :
    (classifyingParameters W hu D hD).d = (normalizedData W hu D hD).xQ := rfl

theorem classifyingParameters_curve (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T) (hD : IsLevelPStructure W 3 D) :
    (classifyingParameters W hu D hD).curve = normalizedCurve W hu D hD :=
  markedNormalParameters_curve _ _ _ _ _

theorem classifyingParameters_variableChange (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : WeierstrassCurve.VariableChange T) :
    classifyingParameters (C • W) (isUnit_three_mul_discriminant_variableChange W hu C)
      (D.variableChange C) (hD.variableChange_three C) = classifyingParameters W hu D hD := by
  apply Parameters.ext
  · exact congrArg WeierstrassCurve.a₁ (normalizedCurve_variableChange W hu D hD C)
  · exact congrArg WeierstrassCurve.a₃ (normalizedCurve_variableChange W hu D hD C)
  · exact congrArg LevelPData.xQ (normalizedData_variableChange W hu D hD C)

variable (R : Type) [CommRing R] [Algebra R T]

/-- The original B,C ring's actual classifying map of a marked equation. -/
def markedClassifyingMap (W : WeierstrassCurve T) (hu : IsUnit ((3 : T) * W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) : CoordinateRing R →ₐ[R] T :=
  normalParameterEval R (classifyingParameters W hu D hD)

theorem markedClassifyingMap_spec (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T) (hD : IsLevelPStructure W 3 D) :
    (normalCurve R).map (markedClassifyingMap R W hu D hD).toRingHom =
      normalizedCurve W hu D hD ∧
    markedClassifyingMap R W hu D hD (normalSecondCoord R) =
      (normalizedData W hu D hD).xQ := by
  constructor
  · exact (normalParameterEval_curve R _).trans (classifyingParameters_curve W hu D hD)
  · exact normalParameterEval_d R _

/-- The actual ring map descends through admissible Weierstrass presentation changes. -/
theorem markedClassifyingMap_variableChange (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (C : WeierstrassCurve.VariableChange T) :
    markedClassifyingMap R (C • W) (isUnit_three_mul_discriminant_variableChange W hu C)
      (D.variableChange C) (hD.variableChange_three C) =
      markedClassifyingMap R W hu D hD := by
  unfold markedClassifyingMap
  rw [classifyingParameters_variableChange]

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.markedClassifyingMap_spec
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedClassifyingMap_variableChange

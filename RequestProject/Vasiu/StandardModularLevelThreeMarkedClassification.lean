import RequestProject.Vasiu.StandardModularLevelThreeMarkedParameters
import RequestProject.External.FLT.LevelThreeNormalForm.CoordinateTransport

/-!
# Classifying arbitrary globally presented coordinate-marked level-three equations

The variable change and the algebra map are both constructed from the genuine
six-field coordinate marking and invertibility of `3 * Δ`. No normalization,
representation, or comparison isomorphism is supplied as input. Local
Weierstrass presentations and descent for arbitrary elliptic schemes remain
separate, as does the original-group Drinfeld-to-coordinate comparison.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open VasiuFLT.ModularCurve

variable (R : Type) [CommRing R]
variable {T : Type*} [CommRing T] [Algebra R T]

/-- An arbitrary nondegenerate coordinate-marked Weierstrass equation has a
unique normalizing change of variables and a unique classifying map from the
original B,C ring, with exact equation and marked-coordinate compatibility. -/
theorem existsUnique_markedClassification
    (W : WeierstrassCurve T) (D : LevelPData T)
    (hu : IsUnit ((3 : T) * W.Δ)) (hD : IsLevelPStructure W 3 D) :
    ∃! C : WeierstrassCurve.VariableChange T,
      IsNormalForm 3 (C • W) (D.variableChange C) ∧
      ∃! f : CoordinateRing R →ₐ[R] T,
        (normalCurve R).map f.toRingHom = C • W ∧
        f (normalSecondCoord R) = (D.variableChange C).xQ := by
  obtain ⟨C, hC, huniq⟩ := hD.existsUnique_variableChange_isNormalForm_three W hu D
  refine ⟨C, ⟨hC, ?_⟩, ?_⟩
  · have hΔ : IsUnit (C • W).Δ :=
      isUnit_of_mul_isUnit_right
        (isUnit_three_mul_discriminant_variableChange W hu C)
    exact existsUnique_markedNormalClassifyingMap R (C • W) (D.variableChange C)
      (hD.variableChange_three C) hC hΔ
  · intro C' hC'
    exact huniq C' hC'.1

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_markedClassification

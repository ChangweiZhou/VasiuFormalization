import RequestProject.Vasiu.StandardModularLevelThreeClassifyingMap
import RequestProject.External.FLT.LevelThreeNormalForm.NormalizationBaseChange

/-! # Naturality of the actual marked classifying map

Normalization and the inverse-coordinate classifier commute with base change.
Together with presentation invariance, these give a natural classifier on
classes of globally presented marked equations.
-/

noncomputable section
universe u
namespace VasiuICM.StandardModularIntegralLevelThree
open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse
variable {T U : Type u} [CommRing T] [CommRing U]

/-- The constructed parameters commute with every coefficient-ring map. -/
theorem classifyingParameters_map (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (f : T →+* U) :
    classifyingParameters (W.map f) (isUnit_three_mul_discriminant_map W hu f)
      (D.map f) (hD.map f) = (classifyingParameters W hu D hD).map f := by
  apply Parameters.ext
  · exact (congrArg WeierstrassCurve.a₁ (normalizedCurve_map W hu D hD f)).symm
  · exact (congrArg WeierstrassCurve.a₃ (normalizedCurve_map W hu D hD f)).symm
  · exact (congrArg LevelPData.xQ (normalizedData_map W hu D hD f)).symm

/-- The classifying morphism of the original ring is natural on algebras. -/
theorem markedClassifyingMap_map (R : Type) [CommRing R] [Algebra R T] [Algebra R U]
    (W : WeierstrassCurve T) (hu : IsUnit ((3 : T) * W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) (f : T →ₐ[R] U) :
    markedClassifyingMap R (W.map f.toRingHom)
      (isUnit_three_mul_discriminant_map W hu f.toRingHom)
      (D.map f.toRingHom) (hD.map f.toRingHom) =
      f.comp (markedClassifyingMap R W hu D hD) := by
  unfold markedClassifyingMap
  rw [classifyingParameters_map, normalParameterEval_map]

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.markedClassifyingMap_map

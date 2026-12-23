import RequestProject.Vasiu.CoefficientStageLeftFlattenTensorLiftSurjectiveNamed

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R B C V : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]
  [CommRing V] [Algebra R0 V]

-- Mathlib v4.34: checking the definitional match takes longer.
set_option maxHeartbeats 1600000 in
/-- Compatibility with the literal coherent-extension target. The named input
maps are definitionally the canonical left scalar tensor maps. -/
theorem coefficientStageLeftFlatten_tensorLift_surjective
    (E : Subalgebra R0 R) (T : Subalgebra E R)
    (l : E ⊗[R0] B →ₐ[E] E ⊗[R0] V)
    (r : E ⊗[R0] C →ₐ[E] E ⊗[R0] V)
    (h : Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageLeftNamedMap E T l) (coefficientStageLeftNamedMap E T r)
      (fun _ _ => Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) l)
      (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) r)
      (fun _ _ => Commute.all _ _)) :=
  coefficientStageLeftNamedFlatten_tensorLift_surjective E T l r h

end VasiuICM
#print axioms VasiuICM.coefficientStageLeftFlatten_tensorLift_surjective

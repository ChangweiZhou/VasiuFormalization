import RequestProject.Vasiu.CoefficientStageLeftFlattenTensorLiftSurjectiveNamed
import RequestProject.Vasiu.TensorLiftOfCoefficientSurjective
import RequestProject.Vasiu.TensorLiftSurjectiveBaseChange

-- Mathlib v4.31: instance search for these iterated tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these iterated tensor products is slower.
set_option maxHeartbeats 1000000

/-! Surjectivity of the SAME pair of diagonal legs persists under ordinary
coefficient enlargement. The nested stage used in the proof has literally
the target subalgebra's carrier; no further stage is chosen. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R B C V : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]
  [CommRing V] [Algebra R0 V]

theorem coefficientStage_tensorLift_surjective_mono
    {E D : Subalgebra R0 R} (hED : E ≤ D)
    (l : E ⊗[R0] B →ₐ[E] E ⊗[R0] V)
    (r : E ⊗[R0] C →ₐ[E] E ⊗[R0] V)
    (h : Function.Surjective (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageScalarMapExtension hED l)
      (coefficientStageScalarMapExtension hED r) (fun _ _ => Commute.all _ _)) := by
  let T : Subalgebra E R :=
    { D.toSubsemiring with algebraMap_mem' := fun e => hED e.property }
  have hlegs := tensorLift_surjective_baseChange (S := T) l r h
  exact coefficientStageLeftNamedFlatten_tensorLift_surjective E T l r hlegs

end VasiuICM
#print axioms VasiuICM.coefficientStage_tensorLift_surjective_mono

import RequestProject.Vasiu.CoefficientStageLeftFlattenTensorLiftSurjectiveNamed
import RequestProject.Vasiu.TensorLiftOfCoefficientSurjective

-- Mathlib v4.31: instance search for these iterated tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these iterated tensor products is slower.
set_option maxHeartbeats 1000000

/-! Direct scalar-diagonal surjectivity to the SAME flattened diagonal.
This avoids an intermediate actual-family nested ring alias. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R B C V : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]
  [CommRing V] [Algebra R0 V]

theorem coefficientStage_scalarDiagonal_surjective_flatten
    (E : Subalgebra R0 R) (T : Subalgebra E R)
    (l : E ⊗[R0] B →ₐ[E] E ⊗[R0] V)
    (r : E ⊗[R0] C →ₐ[E] E ⊗[R0] V)
    (h : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id T T)
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)))) :
    Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageFlatNamedMap E T l) (coefficientStageFlatNamedMap E T r)
      (fun _ _ => Commute.all _ _)) := by
  have hlegs := tensorLift_of_leftCoefficient_surjective (K := E) (S := T) l r h
  exact coefficientStageLeftNamedFlatten_tensorLift_surjective
    (R0 := R0) (R := R) (B := B) (C := C) (V := V) E T l r hlegs

end VasiuICM
#print axioms VasiuICM.coefficientStage_scalarDiagonal_surjective_flatten

import RequestProject.Vasiu.OriginalPrescribedDiagonalMultiplicationFlat
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The diagonal of the ACTUAL projection from the original affine limit is
flat, via native Spec/tensor pullback comparison and the produced filtered
multiplication-flatness proof. No WeaklyEtale premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedDrinfeldLimitProjection_diagonal_flat
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Flat (pullback.diagonal (originalPrescribedDrinfeldLimitProjection R i)) := by
  letI : Module.Flat (OriginalPrescribedDiagonalRing R i)
      (originalPrescribedDrinfeldLimitRing R) := originalPrescribedDiagonal_multiplication_flat R i
  let μ : OriginalPrescribedDiagonalRing R i →+* originalPrescribedDrinfeldLimitRing R :=
    (Algebra.TensorProduct.lmul'
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier).toRingHom
  letI : Flat (Spec.map (CommRingCat.ofHom μ)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (show μ.Flat from originalPrescribedDiagonal_multiplication_flat R i)
  change Flat (pullback.diagonal (Spec.map (CommRingCat.ofHom
    (algebraMap (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
      (originalPrescribedDrinfeldLimitRing R)))))
  rw [diagonal_SpecMap]
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitProjection_diagonal_flat

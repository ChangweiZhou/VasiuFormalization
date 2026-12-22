import RequestProject.Vasiu.OriginalPrescribedDiagonalQuotientSystem
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionFaithfullyFlat
import RequestProject.Vasiu.MappedUnramifiedDiagonalFlat
import RequestProject.Vasiu.DiagonalIdealTensorMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ACTUAL flatness of each finite-stage diagonal quotient above the fixed
base index. The scalar map is the original transition, the tensor map uses
literal colimit inclusions, and its image ideal is proved equal to I_j. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedDiagonalStageRing_flat
    (i j : ThreeDivisibleUnitDrinfeldLevel R) (hij : i ≤ j) :
    Module.Flat (OriginalPrescribedDiagonalRing R i)
      (OriginalPrescribedDiagonalStageRing R i j) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  let E := originalPrescribedDrinfeldAlgebra R j.val j.property
  letI : Algebra D.carrier E.carrier :=
    (originalPrescribedDrinfeldTransition R hij i.property D E).toRingHom.toAlgebra
  letI : Algebra.Etale D.carrier E.carrier :=
    (originalPrescribedDrinfeldTransition_nativeAlgebra R hij i.property D E).1
  let f : E.carrier →ₐ[D.carrier] originalPrescribedDrinfeldLimitRing R :=
    { originalPrescribedLevelToLimitRing R j with
      commutes' := fun a => originalPrescribedLevelToLimitRing_transition R hij a }
  have he : (KaehlerDifferential.ideal D.carrier E.carrier).map
      (Algebra.TensorProduct.map f f).toRingHom = originalPrescribedDiagonalStageIdeal R i j := by
    exact diagonalIdeal_tensorMap D.carrier E.carrier (originalPrescribedDrinfeldLimitRing R) f
  change Module.Flat (OriginalPrescribedDiagonalRing R i)
    ((OriginalPrescribedDiagonalRing R i) ⧸ originalPrescribedDiagonalStageIdeal R i j)
  rw [← he]
  exact mapped_unramified_diagonal_quotient_flat D.carrier E.carrier
    (Algebra.TensorProduct.map f f).toRingHom

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonalStageRing_flat

import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelRingAction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original finite kernel action, viewed over EXACTLY the
composed ground scalars of the outgoing marked-family classifier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
local instance originalKernelGroundScalar : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

def originalCyclicKernelGroundMap : D.carrier →ₐ[R] D.carrier where
  toRingHom := (originalReductionKernelRingMap R hij hthree D C).toRingHom
  commutes' r := (originalReductionKernelRingMap R hij hthree D C).commutes
    (algebraMap R (CoordinateRing R) r)

@[simp] theorem originalCyclicKernelGroundMap_toRingHom :
    (originalCyclicKernelGroundMap R hij hthree D C).toRingHom =
      (originalReductionKernelRingMap R hij hthree D C).toRingHom := rfl

theorem originalCyclicKernelGroundMap_spec :
    Spec.map (CommRingCat.ofHom (originalCyclicKernelGroundMap R hij hthree D C).toRingHom) =
      originalReductionKernelMap R hij hthree D C :=
  originalReductionKernelRingMap_spec R hij hthree D C

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelGroundMap
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelGroundMap_spec

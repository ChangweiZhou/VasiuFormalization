import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original finite-stage transition as an algebra map over the original
ground, with EXACTLY the composed ground scalars used by outgoing classifiers. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
local instance : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

def originalCyclicOutgoingGroundTransition : D.carrier →ₐ[R] E.carrier where
  toRingHom := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
  commutes' r := (originalPrescribedDrinfeldTransition R hij hthree D E).commutes
    (algebraMap R (CoordinateRing R) r)

@[simp] theorem originalCyclicOutgoingGroundTransition_toRingHom :
    (originalCyclicOutgoingGroundTransition R hij hthree D E).toRingHom =
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom := rfl

theorem originalCyclicOutgoingGroundTransition_spec :
    Spec.map (CommRingCat.ofHom (originalCyclicOutgoingGroundTransition R hij hthree D E).toRingHom) =
      originalPrescribedDrinfeldTransitionMap R hij hthree D E :=
  originalPrescribedDrinfeldTransition_spec R hij hthree D E

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingGroundTransition
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingGroundTransition_spec

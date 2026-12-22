import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionLaws
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelMapOverTransition
import RequestProject.Vasiu.SpecOverNativeAlgebraMap
import Mathlib.Algebra.Algebra.Equiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original scheme kernel action induces actual automorphisms of the
SAME coordinate algebra with its existing scalar structure. Spec reverses
composition: the right scheme action therefore gives a direct left ring action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalReductionKernelRingMap (C : drinfeldReductionKernel hij) :
    E.carrier →ₐ[CoordinateRing R] E.carrier :=
  specOverNativeAlgHom (originalReductionKernelMap R hij hthree E C) (by
    rw [← E.baseMap_eq_spec]
    exact originalReductionKernelMap_over R hij hthree E C)

theorem originalReductionKernelRingMap_spec (C : drinfeldReductionKernel hij) :
    Spec.map (CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E C).toRingHom) =
      originalReductionKernelMap R hij hthree E C := specOverNativeAlgHom_spec _ _

theorem originalReductionKernelRingMap_one :
    originalReductionKernelRingMap R hij hthree E 1 = AlgHom.id _ _ := by
  apply algHom_eq_of_spec_eq
  rw [originalReductionKernelRingMap_spec,originalReductionKernelMap_one]
  exact (Spec.map_id _).symm

theorem originalReductionKernelRingMap_mul (C B : drinfeldReductionKernel hij) :
    originalReductionKernelRingMap R hij hthree E (C*B) =
      (originalReductionKernelRingMap R hij hthree E C).comp
        (originalReductionKernelRingMap R hij hthree E B) := by
  apply algHom_eq_of_spec_eq
  change Spec.map (CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E (C*B)).toRingHom) =
    Spec.map ((CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E B).toRingHom) ≫
      (CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E C).toRingHom))
  rw [Spec.map_comp,originalReductionKernelRingMap_spec,originalReductionKernelRingMap_spec,
    originalReductionKernelRingMap_spec,originalReductionKernelMap_mul]

def originalReductionKernelRingAction : MulSemiringAction (drinfeldReductionKernel hij) E.carrier where
  smul C x := originalReductionKernelRingMap R hij hthree E C x
  smul_zero C := map_zero _
  smul_add C := map_add _
  smul_one C := map_one _
  smul_mul C := map_mul _
  one_smul x := by
    change originalReductionKernelRingMap R hij hthree E 1 x = x
    rw [originalReductionKernelRingMap_one]
    rfl
  mul_smul C B x := by
    change originalReductionKernelRingMap R hij hthree E (C*B) x =
      originalReductionKernelRingMap R hij hthree E C
        (originalReductionKernelRingMap R hij hthree E B x)
    rw [originalReductionKernelRingMap_mul]
    rfl

def originalReductionKernelRingSMulCommClass :
    letI := originalReductionKernelRingAction R hij hthree E
    SMulCommClass (drinfeldReductionKernel hij) (CoordinateRing R) E.carrier := by
  letI := originalReductionKernelRingAction R hij hthree E
  exact ⟨fun C r x => (originalReductionKernelRingMap R hij hthree E C).toLinearMap.map_smul r x⟩

theorem originalReductionKernelRingMap_transition
    (D : OriginalPrescribedDrinfeldAlgebra R i) (C : drinfeldReductionKernel hij) :
    (originalReductionKernelRingMap R hij hthree E C).comp
      (originalPrescribedDrinfeldTransition R hij hthree D E) =
        originalPrescribedDrinfeldTransition R hij hthree D E := by
  apply algHom_eq_of_spec_eq
  change Spec.map ((CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom) ≫
      (CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E C).toRingHom)) = _
  rw [Spec.map_comp,originalReductionKernelRingMap_spec,originalPrescribedDrinfeldTransition_spec,
    originalReductionKernelMap_transition]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelRingMap_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelRingAction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelRingSMulCommClass
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelRingMap_transition

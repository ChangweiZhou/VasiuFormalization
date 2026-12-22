import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionLaws
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelGraphsIso
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionSurjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original prescribed divisibility transition is an ACTUAL finite étale
constant-reduction-kernel torsor: the covering, action laws, invariance, and
scheme-theoretic graph comparison are all produced. No torsor/action/cover
package is assumed, and no adelic-level identification is asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalReductionKernelIso (C : drinfeldReductionKernel hij) :
    Spec (CommRingCat.of E.carrier) ≅ Spec (CommRingCat.of E.carrier) where
  hom := originalReductionKernelMap R hij hthree E C
  inv := originalReductionKernelMap R hij hthree E C⁻¹
  hom_inv_id := by rw [originalReductionKernelMap_mul,mul_inv_cancel,originalReductionKernelMap_one]
  inv_hom_id := by rw [originalReductionKernelMap_mul,inv_mul_cancel,originalReductionKernelMap_one]

@[reassoc] theorem originalReductionKernelIso_over (C : drinfeldReductionKernel hij) :
    (originalReductionKernelIso R hij hthree E C).hom ≫
      originalPrescribedDrinfeldTransitionMap R hij hthree D E =
        originalPrescribedDrinfeldTransitionMap R hij hthree D E :=
  originalReductionKernelMap_transition R hij hthree D E C

/-- All finite étale torsor conditions for the literal chosen schemes and maps.
The graph isomorphism has fst = identity and snd = the produced kernel action,
as recorded by `originalReductionKernelGraphsIso_fst` and `_snd`. -/
theorem originalPrescribedDrinfeldTransition_finiteEtaleTorsor :
    IsFinite (originalPrescribedDrinfeldTransitionMap R hij hthree D E) ∧
    Etale (originalPrescribedDrinfeldTransitionMap R hij hthree D E) ∧
    Surjective (originalPrescribedDrinfeldTransitionMap R hij hthree D E) ∧
    originalReductionKernelMap R hij hthree E 1 = 𝟙 _ ∧
    (∀ C B : drinfeldReductionKernel hij,
      originalReductionKernelMap R hij hthree E C ≫ originalReductionKernelMap R hij hthree E B =
        originalReductionKernelMap R hij hthree E (C*B)) ∧
    (∀ C : drinfeldReductionKernel hij,
      originalReductionKernelMap R hij hthree E C ≫
        originalPrescribedDrinfeldTransitionMap R hij hthree D E =
          originalPrescribedDrinfeldTransitionMap R hij hthree D E) ∧
    IsIso (Sigma.desc (originalReductionKernelGraph R hij hthree D E)) :=
  ⟨(originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E).1,
   (originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E).2,
   originalPrescribedDrinfeldTransitionMap_surjective R hij hthree D E,
   originalReductionKernelMap_one R hij hthree E,
   originalReductionKernelMap_mul R hij hthree E,
   originalReductionKernelMap_transition R hij hthree D E,
   originalReductionKernelGraphs_isIso R hij hthree D E⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_finiteEtaleTorsor

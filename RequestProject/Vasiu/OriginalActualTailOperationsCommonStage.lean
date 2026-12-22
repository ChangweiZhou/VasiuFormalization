import RequestProject.Vasiu.OriginalActualTailFiniteMorphismDescent
import RequestProject.Vasiu.OriginalOperationsCommonCoefficientStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Original-tail operation descent. The original operations descend to one actual tail stage. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
local instance actualTailOperationsFullAlgebra :
    Algebra (actualStageRing O0 b) (originalPrescribedDrinfeldLimitRing O0) :=
  actualStageFullAlgebra O0 b
variable (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0))))
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

theorem operations_descend_to_common_actualTail_stage
    [QuasiCompact p0] [QuasiSeparated p0] [LocallyOfFinitePresentation p0] :
    ∃ j : (Under b)ᵒᵖ,
      ∃ aE : ∀ z, actualTailBaseChangeObj (originalOperationStructure p0 z) j ⟶ X0,
        (∀ z, actualTailBaseChangeProjection (originalOperationStructure p0 z) j ≫ aE z =
          originalOperationToFixedModel A p0 e he z) ∧
        (∀ z, aE z ≫ p0 = pullback.fst _ _ ≫ originalOperationStructure p0 z) := by
  exact exists_actualTail_stage_morphism_family
    (originalOperationSource p0) (originalOperationStructure p0) p0
    (originalOperationToFixedModel A p0 e he) (originalOperationToFixedModel_over A p0 e he)
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.operations_descend_to_common_actualTail_stage

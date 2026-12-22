import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStageMapEquations
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSectionRebaseConstructor

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Isolated actual graph projection, independent of the native iso. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeGraph_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    graphOver (g := originalStageCoefficientMap R D) (universalAbelianScheme R).hom
        (originalStageSectionRebase R D P).val (originalStageSectionRebase R D P).property ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) = P.val := by
  have h : graphOver (g := originalStageCoefficientMap R D) (universalAbelianScheme R).hom
        (originalStageSectionRebase R D P).val (originalStageSectionRebase R D P).property ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
        (originalStageSectionRebase R D P).val :=
    graphOver_fst (g := originalStageCoefficientMap R D) (universalAbelianScheme R).hom
      (originalStageSectionRebase R D P).val (originalStageSectionRebase R D P).property
  exact h.trans (originalStageSectionRebase_val R D P)


end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeGraph_projection

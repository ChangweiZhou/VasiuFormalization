import RequestProject.Vasiu.OriginalCompatibleThreeKernelGroup
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelTransitionEquivariance
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionLaws
import RequestProject.Vasiu.OriginalPrescribedLimitDiagramMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Coherent residual matrices act on the SAME literal original affine limit.
Transition compatibility is proved by native matrix reduction, not supplied.
These are right-action maps; no full adelic group identification is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalCompatibleKernelStageMap (c : OriginalCompatibleThreeKernelGroup R)
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedDrinfeldDiagram R).obj (op i) ⟶
      (originalPrescribedDrinfeldDiagram R).obj (op i) :=
  originalReductionKernelMap R (i := (originalUnitDrinfeldLevelThree R).val)
    i.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalCompatibleThreeKernelEval R i c)

theorem originalCompatibleKernelStageMap_compatible
    (c : OriginalCompatibleThreeKernelGroup R) {i j : ThreeDivisibleUnitDrinfeldLevel R}
    (h : i ≤ j) :
    originalCompatibleKernelStageMap R c j ≫
        (originalPrescribedDrinfeldDiagram R).map (homOfLE h).op =
      (originalPrescribedDrinfeldDiagram R).map (homOfLE h).op ≫
        originalCompatibleKernelStageMap R c i := by
  rw [originalPrescribedDrinfeldDiagram_map]
  exact originalReductionKernelMap_transition_equivariant R h i.property
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
    (originalCompatibleThreeKernelEval R i c) (originalCompatibleThreeKernelEval R j c)
    (originalCompatibleThreeKernelEval_reduction R c h)

def originalCompatibleKernelDiagramMap (c : OriginalCompatibleThreeKernelGroup R) :
    originalPrescribedDrinfeldDiagram R ⟶ originalPrescribedDrinfeldDiagram R :=
  originalPrescribedStageMap R (originalCompatibleKernelStageMap R c)
    (originalCompatibleKernelStageMap_compatible R c)

theorem originalCompatibleKernelDiagramMap_one :
    originalCompatibleKernelDiagramMap R 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  change originalCompatibleKernelStageMap R 1 i.unop = 𝟙 _
  unfold originalCompatibleKernelStageMap
  rw [map_one,originalReductionKernelMap_one]
  rfl

theorem originalCompatibleKernelDiagramMap_mul (c d : OriginalCompatibleThreeKernelGroup R) :
    originalCompatibleKernelDiagramMap R c ≫ originalCompatibleKernelDiagramMap R d =
      originalCompatibleKernelDiagramMap R (c*d) := by
  apply NatTrans.ext
  funext i
  change originalCompatibleKernelStageMap R c i.unop ≫
    originalCompatibleKernelStageMap R d i.unop = originalCompatibleKernelStageMap R (c*d) i.unop
  unfold originalCompatibleKernelStageMap
  rw [map_mul,originalReductionKernelMap_mul]

def originalCompatibleKernelLimitMap (c : OriginalCompatibleThreeKernelGroup R) :
    originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R :=
  originalPrescribedLimitMap R (originalCompatibleKernelDiagramMap R c)

@[reassoc] theorem originalCompatibleKernelLimitMap_projection
    (c : OriginalCompatibleThreeKernelGroup R) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalCompatibleKernelLimitMap R c ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ originalCompatibleKernelStageMap R c i :=
  originalPrescribedLimitMap_projection R (originalCompatibleKernelDiagramMap R c) i

theorem originalCompatibleKernelLimitMap_one : originalCompatibleKernelLimitMap R 1 = 𝟙 _ := by
  unfold originalCompatibleKernelLimitMap
  rw [originalCompatibleKernelDiagramMap_one,originalPrescribedLimitMap_id]

theorem originalCompatibleKernelLimitMap_mul (c d : OriginalCompatibleThreeKernelGroup R) :
    originalCompatibleKernelLimitMap R c ≫ originalCompatibleKernelLimitMap R d =
      originalCompatibleKernelLimitMap R (c*d) := by
  unfold originalCompatibleKernelLimitMap
  rw [← originalPrescribedLimitMap_comp,originalCompatibleKernelDiagramMap_mul]

@[reassoc] theorem originalCompatibleKernelLimitMap_over (c : OriginalCompatibleThreeKernelGroup R) :
    originalCompatibleKernelLimitMap R c ≫ originalPrescribedDrinfeldLimitBase R =
      originalPrescribedDrinfeldLimitBase R := by
  unfold originalPrescribedDrinfeldLimitBase
  rw [← Category.assoc,originalCompatibleKernelLimitMap_projection,Category.assoc]
  change _ ≫ (originalReductionKernelMap R _ _ _ _ ≫ _) = _
  rw [originalReductionKernelMap_over]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelStageMap_compatible
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelLimitMap_mul
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelLimitMap_over

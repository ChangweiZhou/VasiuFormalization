import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtaleTower
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import RequestProject.Conditional.VasiuProEtaleCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME Spec of the original ring colimit as an actual limit over the
coefficient base. No chosen replacement apex or projections are introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalPrescribedDrinfeldOverLimitCone :
    Cone (originalPrescribedFiniteEtaleTower R).overDiagram where
  pt := Over.mk (originalPrescribedDrinfeldLimitBase R)
  π :=
    { app := fun j => Over.homMk (originalPrescribedDrinfeldLimitProjection R j.unop)
        (originalPrescribedDrinfeldLimitProjection_over R j.unop)
      naturality := by
        intro i j f
        apply Over.OverMorphism.ext
        change (𝟙 (originalPrescribedDrinfeldLimitScheme R)) ≫
          originalPrescribedDrinfeldLimitProjection R j.unop =
          originalPrescribedDrinfeldLimitProjection R i.unop ≫
            originalPrescribedDrinfeldTransitionMap R
              (show j.unop.val ≤ i.unop.val from leOfHom f.unop) j.unop.property _ _
        rw [Category.id_comp]
        exact (originalPrescribedDrinfeldLimitProjection_compat R (leOfHom f.unop)).symm }

def originalPrescribedDrinfeldOverLimitCone_isLimit :
    IsLimit (originalPrescribedDrinfeldOverLimitCone R) := by
  apply isLimitOfReflects (Over.forget (Spec (CommRingCat.of (CoordinateRing R))))
  let c := (Cones.postcompose (originalPrescribedFiniteEtaleTowerDiagramIso R).inv).obj
    (originalPrescribedDrinfeldLimitCone R)
  have hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv (originalPrescribedFiniteEtaleTowerDiagramIso R)
      (originalPrescribedDrinfeldLimitCone R)).symm (originalPrescribedDrinfeldLimitCone_isLimit R)
  apply hc.ofIsoLimit
  refine Cones.ext (Iso.refl _) ?_
  intro j
  change (originalPrescribedDrinfeldLimitCone R).π.app j ≫ 𝟙 _ =
    (𝟙 (originalPrescribedDrinfeldLimitScheme R)) ≫ originalPrescribedDrinfeldLimitProjection R j.unop
  rw [originalPrescribedDrinfeldLimitCone_projection]
  simp only [Category.comp_id,Category.id_comp]

@[simp] theorem originalPrescribedDrinfeldOverLimitCone_base :
    (originalPrescribedDrinfeldOverLimitCone R).pt.hom = originalPrescribedDrinfeldLimitBase R := rfl

@[simp] theorem originalPrescribedDrinfeldOverLimitCone_projection
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    ((originalPrescribedDrinfeldOverLimitCone R).π.app (op i)).left =
      originalPrescribedDrinfeldLimitProjection R i := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldOverLimitCone_isLimit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldOverLimitCone_base
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldOverLimitCone_projection

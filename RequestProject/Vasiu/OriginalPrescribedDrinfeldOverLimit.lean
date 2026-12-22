import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import Mathlib.CategoryTheory.Comma.Over.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalPrescribedDrinfeldCoefficientTransformation :
    originalPrescribedDrinfeldDiagram R ⟶
      (Functor.const (ThreeDivisibleUnitDrinfeldLevel R)ᵒᵖ).obj
        (Spec (.of (CoordinateRing R))) where
  app i := (originalPrescribedDrinfeldAlgebra R i.unop.val i.unop.property).baseMap
  naturality {i j} f := by
    change Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R
      (show j.unop.val ≤ i.unop.val from leOfHom f.unop) j.unop.property
      (originalPrescribedDrinfeldAlgebra R j.unop.val j.unop.property)
      (originalPrescribedDrinfeldAlgebra R i.unop.val i.unop.property)).toRingHom) ≫ _ = _ ≫ 𝟙 _
    rw [originalPrescribedDrinfeldTransition_spec,
      originalPrescribedDrinfeldTransitionMap_over, Category.comp_id]

def originalPrescribedDrinfeldOverDiagram :
    (ThreeDivisibleUnitDrinfeldLevel R)ᵒᵖ ⥤ Over (Spec (.of (CoordinateRing R))) :=
  Over.lift (originalPrescribedDrinfeldDiagram R)
    (originalPrescribedDrinfeldCoefficientTransformation R)

def originalPrescribedDrinfeldCoefficientOverLimitCone : Cone (originalPrescribedDrinfeldOverDiagram R) :=
  Over.liftCone (originalPrescribedDrinfeldDiagram R)
    (originalPrescribedDrinfeldCoefficientTransformation R)
    (originalPrescribedDrinfeldLimitCone R) (originalPrescribedDrinfeldLimitBase R)
    (fun i => originalPrescribedDrinfeldLimitProjection_over R i.unop)

def originalPrescribedDrinfeldCoefficientOverLimitCone_isLimit :
    IsLimit (originalPrescribedDrinfeldCoefficientOverLimitCone R) :=
  Over.isLimitLiftCone (originalPrescribedDrinfeldDiagram R)
    (originalPrescribedDrinfeldCoefficientTransformation R)
    (originalPrescribedDrinfeldLimitCone R) (originalPrescribedDrinfeldLimitBase R)
    (fun i => originalPrescribedDrinfeldLimitProjection_over R i.unop)
    (originalPrescribedDrinfeldLimitCone_isLimit R)

@[simp] theorem originalPrescribedDrinfeldCoefficientOverLimitCone_projection
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    ((originalPrescribedDrinfeldCoefficientOverLimitCone R).π.app (op i)).left =
      originalPrescribedDrinfeldLimitProjection R i := rfl
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldCoefficientOverLimitCone_isLimit

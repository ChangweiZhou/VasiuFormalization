import RequestProject.Vasiu.OriginalActualStageTensorComparison
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original tail. Literal original tail rings and Specs; no subalgebra index. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (O : Type) [CommRing O] (b : ThreeDivisibleUnitDrinfeldLevel O)

def actualTailRingDiagram : Under b ⥤ CommRingCat :=
  Under.post (X := b) (originalPrescribedDrinfeldRingDiagram O) ⋙
    Under.forget ((originalPrescribedDrinfeldRingDiagram O).obj b)

def actualTailRingCocone : Cocone (actualTailRingDiagram O b) :=
  (Under.forget ((originalPrescribedDrinfeldRingDiagram O).obj b)).mapCocone
    ((colimit.cocone (originalPrescribedDrinfeldRingDiagram O)).underPost b)

def actualTailRingCoconeIsColimit : IsColimit (actualTailRingCocone O b) :=
  isColimitOfPreserves (Under.forget ((originalPrescribedDrinfeldRingDiagram O).obj b))
    ((colimit.isColimit (originalPrescribedDrinfeldRingDiagram O)).underPost b)

def actualTailSpecDiagram : (Under b)ᵒᵖ ⥤ Scheme :=
  (actualTailRingDiagram O b).op ⋙ Scheme.Spec

def actualTailSpecCone : Cone (actualTailSpecDiagram O b) :=
  Scheme.Spec.mapCone (actualTailRingCocone O b).op

def actualTailSpecConeIsLimit : IsLimit (actualTailSpecCone O b) :=
  isLimitOfPreserves Scheme.Spec (actualTailRingCoconeIsColimit O b).op

@[simp] theorem actualTailSpecCone_pt :
    (actualTailSpecCone O b).pt = Spec (.of (originalPrescribedDrinfeldLimitRing O)) := rfl

theorem actualTailSpecCone_projection (j : Under b) :
    (actualTailSpecCone O b).π.app (op j) =
      Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O j.right)) := rfl

instance actualTailSpecDiagram_affine (j : (Under b)ᵒᵖ) :
    IsAffine ((actualTailSpecDiagram O b).obj j) :=
  inferInstanceAs (IsAffine (Spec ((originalPrescribedDrinfeldRingDiagram O).obj j.unop.right)))

instance actualTailSpecDiagram_affineHom {j k : (Under b)ᵒᵖ} (h : j ⟶ k) :
    IsAffineHom ((actualTailSpecDiagram O b).map h) := by
  change IsAffineHom (Spec.map ((originalPrescribedDrinfeldRingDiagram O).map h.unop.right))
  infer_instance

def actualTailSpecStructure : actualTailSpecDiagram O b ⟶
    (Functor.const (Under b)ᵒᵖ).obj (Spec (.of (actualStageRing O b))) where
  app j := Spec.map ((originalPrescribedDrinfeldRingDiagram O).map j.unop.hom)
  naturality {j k} h := by
    simp only [Functor.const_obj_map,Category.comp_id]
    change Spec.map ((originalPrescribedDrinfeldRingDiagram O).map h.unop.right) ≫
      Spec.map ((originalPrescribedDrinfeldRingDiagram O).map k.unop.hom) =
      Spec.map ((originalPrescribedDrinfeldRingDiagram O).map j.unop.hom)
    rw [← Spec.map_comp,← Functor.map_comp]
    congr 2

theorem actualTailSpecCone_structure :
    (actualTailSpecCone O b).π ≫ actualTailSpecStructure O b =
      (Functor.const (Under b)ᵒᵖ).map
        (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) := by
  ext j
  change Spec.map (colimit.ι (originalPrescribedDrinfeldRingDiagram O) j.unop.right) ≫
    Spec.map ((originalPrescribedDrinfeldRingDiagram O).map j.unop.hom) =
    Spec.map (colimit.ι (originalPrescribedDrinfeldRingDiagram O) b)
  rw [← Spec.map_comp,colimit.w]
  all_goals rfl
end VasiuICM
#print axioms VasiuICM.actualTailSpecConeIsLimit
#print axioms VasiuICM.actualTailSpecCone_structure

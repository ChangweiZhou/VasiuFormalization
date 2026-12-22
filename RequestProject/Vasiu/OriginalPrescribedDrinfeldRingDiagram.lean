import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionLaws

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal prescribed coordinate rings on the original three-divisible
invertible-level preorder. Arrows are the actual section-scaling transition
algebra maps. This is not a compact-open-level identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalPrescribedDrinfeldRingDiagram : ThreeDivisibleUnitDrinfeldLevel R ⥤ CommRingCat where
  obj i := CommRingCat.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
  map {i j} f := CommRingCat.ofHom (originalPrescribedDrinfeldTransition R
    (show i.val ≤ j.val from leOfHom f) i.property
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property)).toRingHom
  map_id i := by
    apply Spec.map_injective
    rw [originalPrescribedDrinfeldTransition_spec,Spec.map_id,
      originalPrescribedDrinfeldTransitionMap_refl]
  map_comp {i j k} f g := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    simp only [originalPrescribedDrinfeldTransition_spec]
    exact (originalPrescribedDrinfeldTransitionMap_comp R
      (show i.val ≤ j.val from leOfHom f) (show j.val ≤ k.val from leOfHom g)
      i.property j.property
      (originalPrescribedDrinfeldAlgebra R i.val i.property)
      (originalPrescribedDrinfeldAlgebra R j.val j.property)
      (originalPrescribedDrinfeldAlgebra R k.val k.property)).symm

def originalPrescribedDrinfeldDiagram :
    (ThreeDivisibleUnitDrinfeldLevel R)ᵒᵖ ⥤ Scheme :=
  (originalPrescribedDrinfeldRingDiagram R).op ⋙ Scheme.Spec

theorem originalPrescribedDrinfeldDiagram_map {i j : ThreeDivisibleUnitDrinfeldLevel R}
    (h : i ≤ j) :
    (originalPrescribedDrinfeldDiagram R).map (homOfLE h).op =
      originalPrescribedDrinfeldTransitionMap R (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra R i.val i.property)
        (originalPrescribedDrinfeldAlgebra R j.val j.property) :=
  originalPrescribedDrinfeldTransition_spec R _ _ _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldRingDiagram
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldDiagram_map

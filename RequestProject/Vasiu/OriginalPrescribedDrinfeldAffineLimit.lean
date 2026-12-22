import RequestProject.Vasiu.OriginalPrescribedDrinfeldRingDiagram
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Opposites

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual affine limit of the original prescribed divisibility diagram:
Spec of its literal coordinate-ring colimit. No sequential replacement,
supplied limit comparison, flatness, or extension premise is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalPrescribedDrinfeldLimitRing : CommRingCat :=
  colimit (originalPrescribedDrinfeldRingDiagram R)

def originalPrescribedDrinfeldLimitScheme : Scheme :=
  Spec (originalPrescribedDrinfeldLimitRing R)

def originalPrescribedDrinfeldLimitCone : Cone (originalPrescribedDrinfeldDiagram R) :=
  Scheme.Spec.mapCone (colimit.cocone (originalPrescribedDrinfeldRingDiagram R)).op

def originalPrescribedDrinfeldLimitCone_isLimit :
    IsLimit (originalPrescribedDrinfeldLimitCone R) :=
  isLimitOfPreserves Scheme.Spec
    (colimit.isColimit (originalPrescribedDrinfeldRingDiagram R)).op

def originalPrescribedDrinfeldLimitProjection (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedDrinfeldLimitScheme R ⟶
      Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) :=
  Spec.map (colimit.ι (originalPrescribedDrinfeldRingDiagram R) i)

@[simp] theorem originalPrescribedDrinfeldLimitCone_projection
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedDrinfeldLimitCone R).π.app (op i) =
      originalPrescribedDrinfeldLimitProjection R i := rfl

theorem originalPrescribedDrinfeldLimitProjection_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalPrescribedDrinfeldLimitProjection R j ≫
      originalPrescribedDrinfeldTransitionMap R (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra R i.val i.property)
        (originalPrescribedDrinfeldAlgebra R j.val j.property) =
      originalPrescribedDrinfeldLimitProjection R i := by
  have hh := (originalPrescribedDrinfeldLimitCone R).w (homOfLE h).op
  simpa only [originalPrescribedDrinfeldLimitCone_projection,
    originalPrescribedDrinfeldDiagram_map] using hh

def originalPrescribedDrinfeldLimitBase : originalPrescribedDrinfeldLimitScheme R ⟶
    Spec (CommRingCat.of (CoordinateRing R)) :=
  originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R) ≫
    (originalPrescribedDrinfeldAlgebra R (originalUnitDrinfeldLevelThree R).val
      (originalUnitDrinfeldLevelThree R).property).baseMap

theorem originalPrescribedDrinfeldLimitProjection_over
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedDrinfeldLimitProjection R i ≫
      (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap =
      originalPrescribedDrinfeldLimitBase R := by
  have hi : originalUnitDrinfeldLevelThree R ≤ i := i.property
  rw [← originalPrescribedDrinfeldTransitionMap_over R
    (show (originalUnitDrinfeldLevelThree R).val ≤ i.val from hi)
    (originalUnitDrinfeldLevelThree R).property
    (originalPrescribedDrinfeldAlgebra R (originalUnitDrinfeldLevelThree R).val
      (originalUnitDrinfeldLevelThree R).property)
    (originalPrescribedDrinfeldAlgebra R i.val i.property),
    ← Category.assoc,originalPrescribedDrinfeldLimitProjection_compat R hi]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitCone_isLimit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitCone_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitProjection_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitProjection_over

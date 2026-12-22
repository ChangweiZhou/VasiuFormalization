import RequestProject.Vasiu.OriginalThreeDivisibleLimitCofinality
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-!
UNCOMPILED_WORKING: actual map from the original prescribed limit to the
unrestricted universal Drinfeld limit. The finite-level maps are the original
cut maps. No isomorphism, image characterization, full adelic identification,
healthy extension property, or integral canonical model is asserted.
-/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable (R : Type) [CommRing R]

def originalPrescribedUniversalConeLeg
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedDrinfeldLimitScheme R ⟶ (universalDrinfeldTower R).obj i.val :=
  originalPrescribedDrinfeldLimitProjection R i ≫
    (originalPrescribedDrinfeldAlgebra R i.val i.property).cutMap

theorem originalPrescribedUniversalConeLeg_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalPrescribedUniversalConeLeg R j ≫
      (universalDrinfeldTower R).transition h =
        originalPrescribedUniversalConeLeg R i := by
  unfold originalPrescribedUniversalConeLeg
  rw [Category.assoc]
  change originalPrescribedDrinfeldLimitProjection R j ≫
      originalPrescribedParameterMap R (show i.val ≤ j.val from h)
        (originalPrescribedDrinfeldAlgebra R j.val j.property) = _
  rw [← originalPrescribedDrinfeldTransitionMap_cut R
    (show i.val ≤ j.val from h) i.property
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property),
    ← Category.assoc, originalPrescribedDrinfeldLimitProjection_compat R h]

def originalPrescribedToUniversalDrinfeldLimit :
    originalPrescribedDrinfeldLimitScheme R ⟶ universalDrinfeldLimit R :=
  Classical.choose (universalDrinfeldLimit_existsUnique_lift_threeDivisible R
    (originalPrescribedUniversalConeLeg R)
    (fun h => originalPrescribedUniversalConeLeg_compat R h))

@[reassoc] theorem originalPrescribedToUniversalDrinfeldLimit_projection
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedToUniversalDrinfeldLimit R ≫
      (universalDrinfeldTower R).proj i.val =
        originalPrescribedDrinfeldLimitProjection R i ≫
          (originalPrescribedDrinfeldAlgebra R i.val i.property).cutMap :=
  (Classical.choose_spec (universalDrinfeldLimit_existsUnique_lift_threeDivisible R
    (originalPrescribedUniversalConeLeg R)
    (fun h => originalPrescribedUniversalConeLeg_compat R h))).1 i

theorem originalPrescribedToUniversalDrinfeldLimit_hom_ext
    {Z : Scheme} {f g : Z ⟶ originalPrescribedDrinfeldLimitScheme R}
    (h : f ≫ originalPrescribedToUniversalDrinfeldLimit R =
      g ≫ originalPrescribedToUniversalDrinfeldLimit R) : f = g := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change f ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    g ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  apply (originalPrescribedDrinfeldAlgebra R i.unop.val i.unop.property).cutMap_cancel
  have hh := congrArg (fun k => k ≫ (universalDrinfeldTower R).proj i.unop.val) h
  simpa only [Category.assoc,
    originalPrescribedToUniversalDrinfeldLimit_projection] using hh

instance originalPrescribedToUniversalDrinfeldLimit_mono :
    Mono (originalPrescribedToUniversalDrinfeldLimit R) where
  right_cancellation := fun _ _ h =>
    originalPrescribedToUniversalDrinfeldLimit_hom_ext R h

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedUniversalConeLeg_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit_hom_ext
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit_mono

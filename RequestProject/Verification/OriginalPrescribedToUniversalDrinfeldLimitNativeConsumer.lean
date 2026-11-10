import RequestProject.Vasiu.OriginalPrescribedToUniversalDrinfeldLimit

/-! UNCOMPILED_WORKING: full native statement and literal-body consumers. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
variable (R : Type) [CommRing R]

example (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedUniversalConeLeg R i =
      originalPrescribedDrinfeldLimitProjection R i ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).cutMap := rfl

example {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalPrescribedUniversalConeLeg R j ≫
      (universalDrinfeldTower R).transition h =
        originalPrescribedUniversalConeLeg R i :=
  originalPrescribedUniversalConeLeg_compat R h

example : originalPrescribedDrinfeldLimitScheme R ⟶ universalDrinfeldLimit R :=
  originalPrescribedToUniversalDrinfeldLimit R

example : originalPrescribedToUniversalDrinfeldLimit R =
    Classical.choose (universalDrinfeldLimit_existsUnique_lift_threeDivisible R
      (originalPrescribedUniversalConeLeg R)
      (fun h => originalPrescribedUniversalConeLeg_compat R h)) := rfl

example (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedToUniversalDrinfeldLimit R ≫
      (universalDrinfeldTower R).proj i.val =
        originalPrescribedDrinfeldLimitProjection R i ≫
          (originalPrescribedDrinfeldAlgebra R i.val i.property).cutMap :=
  originalPrescribedToUniversalDrinfeldLimit_projection R i

example {Z : Scheme} {f g : Z ⟶ originalPrescribedDrinfeldLimitScheme R}
    (h : f ≫ originalPrescribedToUniversalDrinfeldLimit R =
      g ≫ originalPrescribedToUniversalDrinfeldLimit R) : f = g :=
  originalPrescribedToUniversalDrinfeldLimit_hom_ext R h

example : Mono (originalPrescribedToUniversalDrinfeldLimit R) :=
  originalPrescribedToUniversalDrinfeldLimit_mono R

example {Z : Scheme} (f g : Z ⟶ originalPrescribedDrinfeldLimitScheme R)
    (h : f ≫ originalPrescribedToUniversalDrinfeldLimit R =
      g ≫ originalPrescribedToUniversalDrinfeldLimit R) : f = g :=
  (cancel_mono (originalPrescribedToUniversalDrinfeldLimit R)).mp h

end VasiuICM.StandardModularUniversalProjectiveCurve

set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 100000
set_option pp.maxSteps 1000000
set_option pp.proofs true in
#check @VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedUniversalConeLeg
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 100000
set_option pp.maxSteps 1000000
set_option pp.proofs true in
#check @VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedUniversalConeLeg_compat
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 100000
set_option pp.maxSteps 1000000
set_option pp.proofs true in
#check @VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 100000
set_option pp.maxSteps 1000000
set_option pp.proofs true in
#check @VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit_projection
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 100000
set_option pp.maxSteps 1000000
set_option pp.proofs true in
#check @VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit_hom_ext
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option format.width 100000
set_option pp.maxSteps 1000000
set_option pp.proofs true in
#check @VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedToUniversalDrinfeldLimit_mono

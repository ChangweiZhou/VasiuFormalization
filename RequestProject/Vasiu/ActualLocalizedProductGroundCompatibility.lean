import RequestProject.Vasiu.ActualLocalizedNativeOverlapGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance relativeBaseProduct_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i) (j : Under i)

theorem actualLocalizedStageProductRight_ground :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
        (actualLocalizedStageRing R i t j))) =
    Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
      (actualLocalizedStageRing R i (s*t) j))) := by
  have h : (actualLocalizedStageProductRight R i s t j).comp
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i t j)) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j) := by
    apply RingHom.ext
    exact actualLocalizedStageProductRight_numerator R i s t j
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProductRight_ground

import RequestProject.Vasiu.ActualLocalizedProductLegs
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance nativeOverlapGeometry_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i) (j : Under i)

theorem actualLocalizedStageGround_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j)))) :=
  IsOpenImmersion.of_isLocalization
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)

theorem actualLocalizedStageProductLeft_ground :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
        (actualLocalizedStageRing R i s j))) =
    Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
      (actualLocalizedStageRing R i (s*t) j))) := by
  have h : (actualLocalizedStageProductLeft R i s t j).comp
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j)) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j) := by
    apply RingHom.ext
    exact actualLocalizedStageProductLeft_numerator R i s t j
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem actualLocalizedStageProductLeft_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
    (actualLocalizedStageRing R i s j)))
  letI : IsOpenImmersion g := actualLocalizedStageGround_open R i s j
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (actualLocalizedStageProductLeft R i s t j)) ≫ g) := by
    change IsOpenImmersion (_ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j))))
    rw [actualLocalizedStageProductLeft_ground]
    exact actualLocalizedStageGround_open R i (s*t) j
  exact IsOpenImmersion.of_comp _ g

theorem actualLocalizedStageProductLeft_self_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s s j))) := by
  letI := actualLocalizedStageGround_open R i s j
  exact (actualLocalizedStageProduct_isPullback R i s s j).isIso_fst_of_mono

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProductLeft_open
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProductLeft_self_isIso

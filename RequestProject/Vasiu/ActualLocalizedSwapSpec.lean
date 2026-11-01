import RequestProject.Vasiu.ActualLocalizedSwapLegs

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSwapSpec_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSwapSpec_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

def actualLocalizedStageSwapSpecIso (j : Under i) :
    Spec (.of (actualLocalizedStageRing R i (t*s) j)) ≅
      Spec (.of (actualLocalizedStageRing R i (s*t) j)) :=
  Scheme.Spec.mapIso (actualLocalizedStageSwapEquiv R i s t j).toRingEquiv.toCommRingCatIso.op

theorem actualLocalizedStageSwapSpecIso_hom_left (j : Under i) :
    (actualLocalizedStageSwapSpecIso R i s t j).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i t s j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i s t j).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageSwap_left R i s t j)

theorem actualLocalizedStageSwapSpecIso_hom_right (j : Under i) :
    (actualLocalizedStageSwapSpecIso R i s t j).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i t s j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageSwapEquiv R i s t j).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageSwap_right R i s t j)

def actualLocalizedFullSwapSpecIso :
    Spec (.of (actualLocalizedFullRing R i (t*s))) ≅
      Spec (.of (actualLocalizedFullRing R i (s*t))) :=
  Scheme.Spec.mapIso (actualLocalizedFullSwapEquiv R i s t).toRingEquiv.toCommRingCatIso.op

theorem actualLocalizedFullSwapSpecIso_hom_left :
    (actualLocalizedFullSwapSpecIso R i s t).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s t)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i t s)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullSwapEquiv R i s t).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullSwap_left R i s t)

theorem actualLocalizedFullSwapSpecIso_hom_right :
    (actualLocalizedFullSwapSpecIso R i s t).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s t)) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i t s)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullSwapEquiv R i s t).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullSwap_right R i s t)

end VasiuICM.StandardModularUniversalProjectiveCurve

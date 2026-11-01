import RequestProject.Vasiu.ActualLocalizedSquareLegs

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSquareSpec_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSquareSpec_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

def actualLocalizedStageSquareSpecIso (j : Under i) :
    Spec (.of (actualLocalizedStageRing R i s j)) ≅
      Spec (.of (actualLocalizedStageRing R i (s*s) j)) :=
  Scheme.Spec.mapIso (actualLocalizedStageSquareEquiv R i s j).toRingEquiv.toCommRingCatIso.op

theorem actualLocalizedStageSquareSpecIso_inv_left (j : Under i) :
    (actualLocalizedStageSquareSpecIso R i s j).inv = Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s s j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageSquareEquiv R i s j).symm.toRingHom) = _
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageSquare_left R i s j)

theorem actualLocalizedStageSquareSpecIso_hom_left (j : Under i) :
    (actualLocalizedStageSquareSpecIso R i s j).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s s j)) = 𝟙 _ := by
  rw [← actualLocalizedStageSquareSpecIso_inv_left R i s j]
  exact (actualLocalizedStageSquareSpecIso R i s j).hom_inv_id

theorem actualLocalizedStageSquareLeft_isIso (j : Under i) :
    IsIso (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s s j))) := by
  rw [← actualLocalizedStageSquareSpecIso_inv_left R i s j]
  infer_instance

theorem actualLocalizedStageSquareSpecIso_inv_right (j : Under i) :
    (actualLocalizedStageSquareSpecIso R i s j).inv = Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s s j)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageSquareEquiv R i s j).symm.toRingHom) = _
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedStageSquare_right R i s j)

theorem actualLocalizedStageSquareSpecIso_hom_right (j : Under i) :
    (actualLocalizedStageSquareSpecIso R i s j).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s s j)) = 𝟙 _ := by
  rw [← actualLocalizedStageSquareSpecIso_inv_right R i s j]
  exact (actualLocalizedStageSquareSpecIso R i s j).hom_inv_id

theorem actualLocalizedStageSquareRight_isIso (j : Under i) :
    IsIso (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s s j))) := by
  rw [← actualLocalizedStageSquareSpecIso_inv_right R i s j]
  infer_instance

def actualLocalizedFullSquareSpecIso :
    Spec (.of (actualLocalizedFullRing R i s)) ≅
      Spec (.of (actualLocalizedFullRing R i (s*s))) :=
  Scheme.Spec.mapIso (actualLocalizedFullSquareEquiv R i s).toRingEquiv.toCommRingCatIso.op

theorem actualLocalizedFullSquareSpecIso_inv_left :
    (actualLocalizedFullSquareSpecIso R i s).inv = Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s s)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullSquareEquiv R i s).symm.toRingHom) = _
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullSquare_left R i s)

theorem actualLocalizedFullSquareSpecIso_hom_left :
    (actualLocalizedFullSquareSpecIso R i s).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s s)) = 𝟙 _ := by
  rw [← actualLocalizedFullSquareSpecIso_inv_left R i s]
  exact (actualLocalizedFullSquareSpecIso R i s).hom_inv_id

theorem actualLocalizedFullSquareLeft_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s s))) := by
  rw [← actualLocalizedFullSquareSpecIso_inv_left R i s]
  infer_instance

theorem actualLocalizedFullSquareSpecIso_inv_right :
    (actualLocalizedFullSquareSpecIso R i s).inv = Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s s)) := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullSquareEquiv R i s).symm.toRingHom) = _
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedFullSquare_right R i s)

theorem actualLocalizedFullSquareSpecIso_hom_right :
    (actualLocalizedFullSquareSpecIso R i s).hom ≫ Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s s)) = 𝟙 _ := by
  rw [← actualLocalizedFullSquareSpecIso_inv_right R i s]
  exact (actualLocalizedFullSquareSpecIso R i s).hom_inv_id

theorem actualLocalizedFullSquareRight_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s s))) := by
  rw [← actualLocalizedFullSquareSpecIso_inv_right R i s]
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve

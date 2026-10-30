import RequestProject.Vasiu.ClassifierNativeSourceIsoSection

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {R : Type} [CommRing R] [Algebra R0 R]
variable (M L : OriginalMarkedFamily R)
variable (E : Grp.mk M.family.toCommGroupSchemeOver.overObj ≅
  Grp.mk L.family.toCommGroupSchemeOver.overObj)

local instance carrierNativeSeparated :
    IsSeparated (projectiveCommGroupScheme (classifierNativeCurve R0 M)).hom := by
  letI : IsProper (structureMorphism (classifierNativeCurve R0 M)) := structureMorphism_isProper _
  exact inferInstanceAs (IsSeparated (structureMorphism (classifierNativeCurve R0 M)))

theorem classifierNativeGroupIso_inv_left :
    (classifierNativeGroupIso R0 M).inv.hom.hom.left = (classifierNativeIso R0 M).inv :=
  M.family.pointedGroupObjectIso_inv_left _ _ _ _

theorem classifierNativeSourceGroupIso_hom_left :
    (classifierNativeSourceGroupIso R0 M L E).hom.hom.hom.left =
      (classifierNativeIso R0 M).inv ≫ E.hom.hom.hom.left ≫ (classifierNativeIso R0 L).hom := by
  change ((classifierNativeGroupIso R0 M).inv.hom.hom.left ≫ E.hom.hom.hom.left) ≫
    (classifierNativeGroupIso R0 L).hom.hom.hom.left = _
  rw [classifierNativeGroupIso_inv_left,classifierNativeGroupIso_hom_left,Category.assoc]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSourceGroupIso_hom_left

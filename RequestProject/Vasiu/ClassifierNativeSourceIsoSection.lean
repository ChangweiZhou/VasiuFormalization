import RequestProject.Vasiu.OriginalMarkedClassifierNativeSectionHom

/-! Functorial native-section alignment through an actual family group iso.
No equality of native Weierstrass models or classifying maps is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {R : Type} [CommRing R] [Algebra R0 R]
variable (M L : OriginalMarkedFamily R)
variable (E : Grp.mk M.family.toCommGroupSchemeOver.overObj ≅
  Grp.mk L.family.toCommGroupSchemeOver.overObj)

def classifierNativeSourceGroupIso :
    Grp.mk (projectiveCommGroupScheme (classifierNativeCurve R0 M)).overObj ≅
      Grp.mk (projectiveCommGroupScheme (classifierNativeCurve R0 L)).overObj :=
  (classifierNativeGroupIso R0 M).symm ≪≫ E ≪≫ classifierNativeGroupIso R0 L

theorem classifierNativeSourceGroupIso_section
    (U : SchemeHomOver (𝟙 (Spec (.of R))) M.family.hom)
    (V : SchemeHomOver (𝟙 (Spec (.of R))) L.family.hom)
    (hU : schemeHomOverToOverHom U ≫ E.hom.hom.hom=schemeHomOverToOverHom V) :
    schemeHomOverToOverHom (classifierNativeSection R0 M U) ≫
      (classifierNativeSourceGroupIso R0 M L E).hom.hom.hom =
        schemeHomOverToOverHom (classifierNativeSection R0 L V) := by
  rw [classifierNativeSection_overHom,classifierNativeSection_overHom]
  -- Mathlib v4.31: a single `change` here times out; rewrite through named equalities.
  let SW := (Grp.forget _).mapIso (classifierNativeGroupIso R0 M)
  have hSh : (classifierNativeGroupIso R0 M).hom.hom.hom = SW.hom := rfl
  have hS : (classifierNativeSourceGroupIso R0 M L E).hom.hom.hom =
      SW.inv ≫ E.hom.hom.hom ≫ (classifierNativeGroupIso R0 L).hom.hom.hom := rfl
  rw [hSh,hS,Category.assoc,SW.hom_inv_id_assoc,←Category.assoc,hU]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSourceGroupIso_section

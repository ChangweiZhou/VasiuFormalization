import RequestProject.Vasiu.OriginalMarkedClassifierNativeCurve

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Arbitrary sections and full intrinsic bases are carried to the actual
classifier-native cubic. The original section need not descend to the old
universal coefficient base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

local instance classifierNativeSeparated :
    IsSeparated (projectiveCommGroupScheme (classifierNativeCurve R0 M)).hom := by
  letI : IsProper (structureMorphism (classifierNativeCurve R0 M)) := structureMorphism_isProper _
  exact inferInstanceAs (IsSeparated (structureMorphism (classifierNativeCurve R0 M)))

def classifierNativeSection
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of T)))
      (projectiveCommGroupScheme (classifierNativeCurve R0 M)).hom :=
  ⟨P.val ≫ (classifierNativeIso R0 M).hom, by
    change (P.val ≫ (classifierNativeIso R0 M).hom) ≫
      structureMorphism (classifierNativeCurve R0 M) = 𝟙 _
    rw [Category.assoc,classifierNativeIso_over,P.property]⟩

theorem classifierNativeSection_basis_iff (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) :
    (projectiveCommGroupScheme (classifierNativeCurve R0 M)).IsDrinfeldBasisOver n (𝟙 _)
      (classifierNativeSection R0 M P) (classifierNativeSection R0 M Q) ↔
      M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver n (𝟙 _) P Q :=
  M.family.isDrinfeldBasisOver_pointedIso_iff
    (projectiveCommGroupScheme (classifierNativeCurve R0 M))
    (classifierNativeIso R0 M) (classifierNativeIso_over R0 M)
    (classifierNativeIso_origin R0 M) n (𝟙 _) P Q

def classifierNativeGroupIso :
    Grp.mk M.family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (projectiveCommGroupScheme (classifierNativeCurve R0 M)).overObj :=
  M.family.pointedGroupObjectIso
    (projectiveCommGroupScheme (classifierNativeCurve R0 M))
    (classifierNativeIso R0 M) (classifierNativeIso_over R0 M)
    (classifierNativeIso_origin R0 M)

theorem classifierNativeGroupIso_hom_left :
    (classifierNativeGroupIso R0 M).hom.hom.hom.left = (classifierNativeIso R0 M).hom :=
  M.family.pointedGroupObjectIso_hom_left _ _ _ _

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_basis_iff
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeGroupIso_hom_left

import RequestProject.Vasiu.UniversalMarkedPullbackClassifier
import RequestProject.Vasiu.NativeModelCoefficientRestrictionSections
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCoefficientSections

/-! The actual universal pullback object compared with the literal native
coefficient-changed marked equation, preserving its original three sections. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (phi : CoordinateRing R →ₐ[R] T)

def universalMarkedPullbackNativeIso :
    (universalMarkedPullbackObject R phi).carrier ≅
      projectiveScheme ((universalMarkedPresentation R).map phi.toRingHom).curve :=
  nativeModelCoefficientRestrictionIso (structureMorphism (universalCurve R))
    (universalCurve R) (Iso.refl _) (Category.id_comp _) phi.toRingHom

@[reassoc] theorem universalMarkedPullbackNativeIso_over :
    (universalMarkedPullbackNativeIso R phi).hom ≫
      structureMorphism ((universalMarkedPresentation R).map phi.toRingHom).curve =
      (universalMarkedPullbackObject R phi).hom :=
  nativeModelCoefficientRestrictionIso_over (structureMorphism (universalCurve R))
    (universalCurve R) (Iso.refl _) (Category.id_comp _) phi.toRingHom

theorem universalMarkedPullbackNativeIso_origin :
    (universalMarkedPullbackObject R phi).one ≫ (universalMarkedPullbackNativeIso R phi).hom =
      yOriginSection ((universalMarkedPresentation R).map phi.toRingHom).curve := by
  have h := (universalMarkedPullback_originalComparison R phi).2.1
  simp only [Iso.refl_hom,Category.comp_id] at h
  rw [h]
  exact nativeModelCoefficientRestrictionIso_origin
    (structureMorphism (universalCurve R)) (universalCurve R) (Iso.refl _)
    (Category.id_comp _) phi.toRingHom
    (yOriginSection (universalCurve R)) (yOriginSection_over _) (Category.comp_id _)

theorem universalMarkedPullbackNativeIso_first :
    (universalMarkedPullbackFirst R phi).val ≫ (universalMarkedPullbackNativeIso R phi).hom =
      ((universalMarkedPresentation R).map phi.toRingHom).firstSection := by
  have h := (universalMarkedPullback_originalComparison R phi).2.2.1
  simp only [Iso.refl_hom,Category.comp_id] at h
  rw [h]
  exact nativeModelCoefficientRestrictionIso_baseChanged_section
    (structureMorphism (universalCurve R)) (universalCurve R) (Iso.refl _)
    (Category.id_comp _) phi.toRingHom _ (affineAlgSection_over _ _) _ _
    (affineAlgSection_over _ _) (Category.comp_id _)
    ((universalMarkedPresentation R).firstSection_coefficient phi.toRingHom)

theorem universalMarkedPullbackNativeIso_second :
    (universalMarkedPullbackSecond R phi).val ≫ (universalMarkedPullbackNativeIso R phi).hom =
      ((universalMarkedPresentation R).map phi.toRingHom).secondSection := by
  have h := (universalMarkedPullback_originalComparison R phi).2.2.2
  simp only [Iso.refl_hom,Category.comp_id] at h
  rw [h]
  exact nativeModelCoefficientRestrictionIso_baseChanged_section
    (structureMorphism (universalCurve R)) (universalCurve R) (Iso.refl _)
    (Category.id_comp _) phi.toRingHom _ (affineAlgSection_over _ _) _ _
    (affineAlgSection_over _ _) (Category.comp_id _)
    ((universalMarkedPresentation R).secondSection_coefficient phi.toRingHom)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackNativeIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackNativeIso_over
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackNativeIso_origin
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackNativeIso_first
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackNativeIso_second

import RequestProject.Vasiu.UniversalMarkedPullbackObject
import RequestProject.Vasiu.OriginalMarkedGroundClassifier

/-! Forward-after-inverse for actual fixed-ground marked families. This is
an equality of the canonical classifier with the original coefficient map;
it is not an equivalence with a raw type of presentations. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve WeierstrassCubic AbelianSchemeCore
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (phi : CoordinateRing R →ₐ[R] T)

theorem universalMarkedPullback_originalComparison :
    OriginalGroundMarkedUniversalComparison R (universalMarkedPullbackObject R phi)
      (universalMarkedPullbackFirst R phi) (universalMarkedPullbackSecond R phi)
      (Spec.map (CommRingCat.ofHom phi.toRingHom)) (Iso.refl _) := by
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  refine ⟨?_,?_,?_,?_⟩
  · exact Category.id_comp _
  · simp only [Iso.refl_hom,Category.comp_id]
    apply pullback.hom_ext
    · exact ((universalAbelianScheme R).baseChange_one_comp_fst k).trans
        (sectionBaseChangeLift_fst _ _ _ _).symm
    · exact ((universalAbelianScheme R).baseChange k).one_hom.trans
        (sectionBaseChangeLift_snd _ _ _ _).symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change ((universalAbelianScheme R).localMarkedLiftSection k (universalIntrinsicFirst R)).1 = _
    apply pullback.hom_ext
    · rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,
        sectionBaseChangeLift_fst,universalIntrinsicFirst_val]
      exact (sectionBaseChangeLift_fst (structureMorphism (universalCurve R))
        (universalMarkedPresentation R).firstSection (affineAlgSection_over _ _) k).symm
    · rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,
        sectionBaseChangeLift_snd]
      exact (sectionBaseChangeLift_snd (structureMorphism (universalCurve R))
        (universalMarkedPresentation R).firstSection (affineAlgSection_over _ _) k).symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change ((universalAbelianScheme R).localMarkedLiftSection k (universalIntrinsicSecond R)).1 = _
    apply pullback.hom_ext
    · rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,
        sectionBaseChangeLift_fst,universalIntrinsicSecond_val]
      exact (sectionBaseChangeLift_fst (structureMorphism (universalCurve R))
        (universalMarkedPresentation R).secondSection (affineAlgSection_over _ _) k).symm
    · rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,
        sectionBaseChangeLift_snd]
      exact (sectionBaseChangeLift_snd (structureMorphism (universalCurve R))
        (universalMarkedPresentation R).secondSection (affineAlgSection_over _ _) k).symm

theorem universalMarkedPullback_classifier :
    originalMarkedGroundClassifier R (universalMarkedPullbackObject R phi)
      (universalMarkedPullbackFirst R phi) (universalMarkedPullbackSecond R phi)
      (universalMarkedPullback_isDrinfeldBasis R phi)
      (universalMarkedPullback_three_isUnit R phi) =
      Spec.map (CommRingCat.ofHom phi.toRingHom) := by
  have hbase : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact phi.comp_algebraMap
  exact (originalMarkedGroundClassifier_eq_of_comparison R
    (universalMarkedPullbackObject R phi) (universalMarkedPullbackFirst R phi)
    (universalMarkedPullbackSecond R phi) (universalMarkedPullback_isDrinfeldBasis R phi)
    (universalMarkedPullback_three_isUnit R phi) _ hbase (Iso.refl _)
    (universalMarkedPullback_originalComparison R phi)).symm

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullback_originalComparison
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullback_classifier

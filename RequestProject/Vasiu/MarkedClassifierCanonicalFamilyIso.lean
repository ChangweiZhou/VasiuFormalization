import RequestProject.Vasiu.StandardModularLevelThreeMarkedGroupFamily
import RequestProject.Vasiu.StandardModularLevelThreeLocalClassifyingGluing

/-! The actual local family comparison over the computed classifier itself,
not an existentially supplied classifying algebra map. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]

theorem exists_markedClassifier_familyIso (M : MarkedPresentation T) :
    let phi := markedClassifyingMap R M.curve M.unit_condition M.marking M.isLevel
    ∃ e : projectiveScheme M.curve ≅ projectiveScheme (originalMarkedPullback R phi).curve,
      e.hom ≫ structureMorphism (originalMarkedPullback R phi).curve = structureMorphism M.curve ∧
      yOriginSection M.curve ≫ e.hom = yOriginSection (originalMarkedPullback R phi).curve ∧
      M.firstSection ≫ e.hom = (originalMarkedPullback R phi).firstSection ∧
      M.secondSection ≫ e.hom = (originalMarkedPullback R phi).secondSection ∧
      IsPullback (e.hom ≫ projectiveCoefficientMap (universalCurve R) phi.toRingHom)
        (structureMorphism M.curve) (structureMorphism (universalCurve R))
        (markedClassifierMorphism R M) := by
  let phi := markedClassifyingMap R M.curve M.unit_condition M.marking M.isLevel
  have hEq : MarkedPresentation.IsEquivalent (originalMarkedPullback R phi) M := by
    simpa only [markedPresentationClassifyingEquiv_mk] using! originalMarkedPullback_equivalent R M
  obtain ⟨v,hv⟩ := (MarkedPresentation.isEquivalent_iff_exists_variableChange _ _).mp hEq
  let e := (originalMarkedPullback R phi).projectiveIsoOfChange M v hv
  have he := (originalMarkedPullback R phi).projectiveIsoOfChange_over M v hv
  refine ⟨e,he,(originalMarkedPullback R phi).origin_projectiveIsoOfChange M v hv,
    (originalMarkedPullback R phi).firstSection_projectiveIsoOfChange M v hv,
    (originalMarkedPullback R phi).secondSection_projectiveIsoOfChange M v hv,?_⟩
  change IsPullback (e.hom ≫ projectiveCoefficientMap (universalCurve R) phi.toRingHom)
    (structureMorphism M.curve) (structureMorphism (universalCurve R))
    (Spec.map (CommRingCat.ofHom phi.toRingHom))
  apply (projectiveCoefficient_isPullback (universalCurve R) phi.toRingHom).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom,Category.comp_id]
  · simpa only [Iso.refl_hom,Category.comp_id] using! he
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.exists_markedClassifier_familyIso

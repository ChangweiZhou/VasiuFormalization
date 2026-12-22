import RequestProject.Vasiu.MarkedCartesianNativeSections
import RequestProject.Vasiu.MarkedPresentationCommonOriginalModel
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily

/-! Intrinsic uniqueness of the classifying algebra map from arbitrary actual
Cartesian comparisons of the same original marked family. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

theorem markedCartesianClassifier_unique
    (R : Type) [CommRing R] {B : Type} [CommRing B] [Algebra R B]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of B))
    (phi psi : CoordinateRing R →ₐ[R] B)
    (f g : X ⟶ projectiveScheme (universalCurve R))
    (Hf : IsPullback f p (structureMorphism (universalCurve R)) (Spec.map (CommRingCat.ofHom phi.toRingHom)))
    (Hg : IsPullback g p (structureMorphism (universalCurve R)) (Spec.map (CommRingCat.ofHom psi.toRingHom)))
    (s0 s1 s2 : Spec (.of B) ⟶ X)
    (hs0 : s0 ≫ p = 𝟙 _) (hs1 : s1 ≫ p = 𝟙 _) (hs2 : s2 ≫ p = 𝟙 _)
    (hf0 : s0 ≫ f = Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ yOriginSection (universalCurve R))
    (hg0 : s0 ≫ g = Spec.map (CommRingCat.ofHom psi.toRingHom) ≫ yOriginSection (universalCurve R))
    (hf1 : s1 ≫ f = Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ (universalMarkedPresentation R).firstSection)
    (hg1 : s1 ≫ g = Spec.map (CommRingCat.ofHom psi.toRingHom) ≫ (universalMarkedPresentation R).firstSection)
    (hf2 : s2 ≫ f = Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ (universalMarkedPresentation R).secondSection)
    (hg2 : s2 ≫ g = Spec.map (CommRingCat.ofHom psi.toRingHom) ≫ (universalMarkedPresentation R).secondSection) :
    phi = psi := by
  let M := universalMarkedPresentation R
  let e := markedCartesianNativeIso M phi.toRingHom p f Hf
  let d := markedCartesianNativeIso M psi.toRingHom p g Hg
  obtain ⟨he0,he1,he2⟩ := markedCartesianNativeIso_marked M phi.toRingHom p f Hf
    s0 s1 s2 hs0 hs1 hs2 hf0 hf1 hf2
  obtain ⟨hd0,hd1,hd2⟩ := markedCartesianNativeIso_marked M psi.toRingHom p g Hg
    s0 s1 s2 hs0 hs1 hs2 hg0 hg1 hg2
  have hEq : MarkedPresentation.IsEquivalent (originalMarkedPullback R phi) (originalMarkedPullback R psi) :=
    MarkedPresentation.isEquivalent_of_common_original_model
      (originalMarkedPullback R phi) (originalMarkedPullback R psi) p s0 s1 s2 e d
      (markedCartesianNativeIso_over M phi.toRingHom p f Hf)
      (markedCartesianNativeIso_over M psi.toRingHom p g Hg) he0 hd0 he1 hd1 he2 hd2
  have hclass : markedPresentationClass (originalMarkedPullback R phi) =
      markedPresentationClass (originalMarkedPullback R psi) := Quotient.sound hEq
  have h := congrArg (markedPresentationClassifyingEquiv R) hclass
  simpa only [originalMarkedPullback_classifier] using! h

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedCartesianClassifier_unique

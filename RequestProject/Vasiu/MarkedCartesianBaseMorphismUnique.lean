import RequestProject.Vasiu.MarkedCartesianClassifierUnique
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

/-! Intrinsic uniqueness of an arbitrary actual classifying scheme morphism,
with the native scalar structures retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

theorem markedCartesianBaseMorphism_unique
    (R : Type) [CommRing R] {B : Type} [CommRing B] [Algebra R B]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of B))
    (F G : Spec (.of B) ⟶ Spec (.of (CoordinateRing R)))
    (hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hG : G ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (f g : X ⟶ projectiveScheme (universalCurve R))
    (Hf : IsPullback f p (structureMorphism (universalCurve R)) F)
    (Hg : IsPullback g p (structureMorphism (universalCurve R)) G)
    (s0 s1 s2 : Spec (.of B) ⟶ X)
    (hs0 : s0 ≫ p = 𝟙 _) (hs1 : s1 ≫ p = 𝟙 _) (hs2 : s2 ≫ p = 𝟙 _)
    (hf0 : s0 ≫ f = F ≫ yOriginSection (universalCurve R))
    (hg0 : s0 ≫ g = G ≫ yOriginSection (universalCurve R))
    (hf1 : s1 ≫ f = F ≫ (universalMarkedPresentation R).firstSection)
    (hg1 : s1 ≫ g = G ≫ (universalMarkedPresentation R).firstSection)
    (hf2 : s2 ≫ f = F ≫ (universalMarkedPresentation R).secondSection)
    (hg2 : s2 ≫ g = G ≫ (universalMarkedPresentation R).secondSection) : F = G := by
  obtain ⟨phi,hphi,_⟩ := existsUnique_nativeAlgHom_of_spec_over (R := R) F hF
  obtain ⟨psi,hpsi,_⟩ := existsUnique_nativeAlgHom_of_spec_over (R := R) G hG
  subst F
  subst G
  have h := markedCartesianClassifier_unique R p phi psi f g Hf Hg s0 s1 s2 hs0 hs1 hs2
    hf0 hg0 hf1 hg1 hf2 hg2
  exact congrArg (fun z => Spec.map (CommRingCat.ofHom z.toRingHom)) h

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedCartesianBaseMorphism_unique

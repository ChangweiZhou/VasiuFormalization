import RequestProject.Vasiu.MarkedCartesianComparisonUnique

/-! The produced native model of a Cartesian marked comparison retains all
three original sections, for later intrinsic classifier uniqueness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

theorem markedCartesianNativeIso_marked
    {R B : Type u} [CommRing R] [CommRing B] {X : Scheme.{u}}
    (M : MarkedPresentation R) (rho : R →+* B) (p : X ⟶ Spec (.of B))
    (f : X ⟶ projectiveScheme M.curve)
    (H : IsPullback f p (structureMorphism M.curve) (Spec.map (CommRingCat.ofHom rho)))
    (s0 s1 s2 : Spec (.of B) ⟶ X)
    (hs0 : s0 ≫ p = 𝟙 _) (hs1 : s1 ≫ p = 𝟙 _) (hs2 : s2 ≫ p = 𝟙 _)
    (hf0 : s0 ≫ f = Spec.map (CommRingCat.ofHom rho) ≫ yOriginSection M.curve)
    (hf1 : s1 ≫ f = Spec.map (CommRingCat.ofHom rho) ≫ M.firstSection)
    (hf2 : s2 ≫ f = Spec.map (CommRingCat.ofHom rho) ≫ M.secondSection) :
    s0 ≫ (markedCartesianNativeIso M rho p f H).hom = yOriginSection (M.map rho).curve ∧
    s1 ≫ (markedCartesianNativeIso M rho p f H).hom = (M.map rho).firstSection ∧
    s2 ≫ (markedCartesianNativeIso M rho p f H).hom = (M.map rho).secondSection := by
  refine ⟨?_,?_,?_⟩
  · exact markedCartesianNativeIso_section M rho p f H s0 hs0 _
      (yOriginSection_over (M.map rho).curve)
      (hf0.trans (yOriginSection_projectiveCoefficientMap M.curve rho).symm)
  · exact markedCartesianNativeIso_section M rho p f H s1 hs1 _
      (affineAlgSection_over (M.map rho).curve _) (hf1.trans (M.firstSection_coefficient rho).symm)
  · exact markedCartesianNativeIso_section M rho p f H s2 hs2 _
      (affineAlgSection_over (M.map rho).curve _) (hf2.trans (M.secondSection_coefficient rho).symm)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedCartesianNativeIso_marked

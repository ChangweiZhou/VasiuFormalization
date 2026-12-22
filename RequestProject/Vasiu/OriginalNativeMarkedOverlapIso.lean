import RequestProject.Vasiu.OriginalNativeCoefficientOverlapIso
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCoefficientSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual overlap iso of two models of one original family preserves the
ordered original marking. No overlap iso or change of variables is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem exists_originalNativeMarkedOverlapIso
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    {R1 R2 B : Type u} [CommRing R1] [CommRing R2] [CommRing B]
    (a : Spec (CommRingCat.of R1) ⟶ S) (b : Spec (CommRingCat.of R2) ⟶ S)
    (P : MarkedPresentation R1) (Q : MarkedPresentation R2)
    (eP : (A.baseChange a).carrier ≅ projectiveScheme P.curve)
    (eQ : (A.baseChange b).carrier ≅ projectiveScheme Q.curve)
    (heP : eP.hom ≫ structureMorphism P.curve = (A.baseChange a).hom)
    (heQ : eQ.hom ≫ structureMorphism Q.curve = (A.baseChange b).hom)
    (hOP : (A.baseChange a).one ≫ eP.hom = yOriginSection P.curve)
    (hOQ : (A.baseChange b).one ≫ eQ.hom = yOriginSection Q.curve)
    (s t : S ⟶ A.carrier) (hs : s ≫ A.hom = 𝟙 S) (ht : t ≫ A.hom = 𝟙 S)
    (hPs : sectionBaseChangeLift A.hom s hs a ≫ eP.hom = P.firstSection)
    (hQs : sectionBaseChangeLift A.hom s hs b ≫ eQ.hom = Q.firstSection)
    (hPt : sectionBaseChangeLift A.hom t ht a ≫ eP.hom = P.secondSection)
    (hQt : sectionBaseChangeLift A.hom t ht b ≫ eQ.hom = Q.secondSection)
    (f : R1 →+* B) (g : R2 →+* B)
    (hbase : Spec.map (CommRingCat.ofHom f) ≫ a = Spec.map (CommRingCat.ofHom g) ≫ b) :
    ∃ E : projectiveScheme (Q.map g).curve ≅ projectiveScheme (P.map f).curve,
      E.hom ≫ structureMorphism (P.map f).curve = structureMorphism (Q.map g).curve ∧
      yOriginSection (Q.map g).curve ≫ E.hom = yOriginSection (P.map f).curve ∧
      (Q.map g).firstSection ≫ E.hom = (P.map f).firstSection ∧
      (Q.map g).secondSection ≫ E.hom = (P.map f).secondSection := by
  obtain ⟨E,hE,hO,hsections⟩ := A.exists_originalNativeCoefficientOverlapIso
    a b P.curve Q.curve eP eQ heP heQ hOP hOQ f g hbase
  refine ⟨E,hE,hO,?_,?_⟩
  · apply hsections s hs
    · exact A.originalNativeCoefficientModelRestrictionIso_section a P.curve eP heP f
        s hs P.firstSection (P.map f).firstSection
        (affineAlgSection_over (P.map f).curve _) hPs (P.firstSection_coefficient f)
    · exact A.originalNativeCoefficientModelRestrictionIso_section b Q.curve eQ heQ g
        s hs Q.firstSection (Q.map g).firstSection
        (affineAlgSection_over (Q.map g).curve _) hQs (Q.firstSection_coefficient g)
  · apply hsections t ht
    · exact A.originalNativeCoefficientModelRestrictionIso_section a P.curve eP heP f
        t ht P.secondSection (P.map f).secondSection
        (affineAlgSection_over (P.map f).curve _) hPt (P.secondSection_coefficient f)
    · exact A.originalNativeCoefficientModelRestrictionIso_section b Q.curve eQ heQ g
        t ht Q.secondSection (Q.map g).secondSection
        (affineAlgSection_over (Q.map g).curve _) hQt (Q.secondSection_coefficient g)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalNativeMarkedOverlapIso

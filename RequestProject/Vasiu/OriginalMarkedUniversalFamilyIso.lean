import RequestProject.Vasiu.OriginalMarkedUniversalLocalData
import RequestProject.Vasiu.MarkedCartesianLocalCompatibility
import RequestProject.Vasiu.CartesianCarrierGluingSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original marked abelian curve is the actual pullback of the original
universal native family. The classifier, carrier iso, and all three section
readbacks are produced from the original data alone. Universe-zero scope. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem exists_originalMarked_universalFamilyIso
    {R : Type} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : R)) :
    ∃ F : Spec (.of R) ⟶ Spec (.of (CoordinateRing R)),
    ∃ e : A.carrier ≅ pullback (structureMorphism (universalCurve R)) F,
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = 𝟙 _ ∧
      e.hom ≫ pullback.snd (structureMorphism (universalCurve R)) F = A.hom ∧
      A.one ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R))
        (yOriginSection (universalCurve R)) (yOriginSection_over (universalCurve R)) F ∧
      P.1 ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R))
        (universalMarkedPresentation R).firstSection
        (affineAlgSection_over (universalCurve R) _) F ∧
      Q.1 ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R))
        (universalMarkedPresentation R).secondSection
        (affineAlgSection_over (universalCurve R) _) F := by
  classical
  obtain ⟨C,F,f,hF,H,h0,h1,h2⟩ := A.exists_originalMarked_universalLocalData P Q hb h3
  have hf := markedCartesianLocalMaps_compatible A.hom (universalMarkedPresentation R) F
    C.openCover f H A.one P.1 Q.1 A.one_hom P.2 Q.2 h0 h1 h2
  let e := gluedCartesianCarrierIso A.hom (structureMorphism (universalCurve R)) F C.openCover f hf H
  have hs (s : Spec (.of R) ⟶ A.carrier) (hsp : s ≫ A.hom = 𝟙 _)
      (t : Spec (.of (CoordinateRing R)) ⟶ projectiveScheme (universalCurve R))
      (ht : t ≫ structureMorphism (universalCurve R) = 𝟙 _)
      (hmark : ∀ i, sectionBaseChangeLift A.hom s hsp (C.f i) ≫ f i = (C.f i ≫ F) ≫ t) :
      s ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R)) t ht F := by
    apply gluedCartesianCarrierIso_section A.hom (structureMorphism (universalCurve R)) F
      C.openCover f hf H s hsp t ht (fun i => sectionBaseChangeLift A.hom s hsp (C.f i))
    · intro i
      exact sectionBaseChangeLift_fst A.hom s hsp (C.f i)
    · intro i
      simpa only [Category.assoc] using! hmark i
  refine ⟨F,e,hF,gluedCartesianCarrierIso_hom_snd A.hom _ F C.openCover f hf H,?_,?_,?_⟩
  · exact hs A.one A.one_hom _ (yOriginSection_over (universalCurve R)) h0
  · exact hs P.1 P.2 _ (affineAlgSection_over (universalCurve R) _) h1
  · exact hs Q.1 Q.2 _ (affineAlgSection_over (universalCurve R) _) h2

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalMarked_universalFamilyIso

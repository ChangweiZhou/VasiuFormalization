import RequestProject.Vasiu.OriginalMarkedUniversalFamilyIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact comparison predicate and actual Cartesian readbacks for competing
original marked universal-family isomorphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable {R : Type} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (F : Spec (.of R) ⟶ Spec (.of (CoordinateRing R)))
    (e : A.carrier ≅ pullback (structureMorphism (universalCurve R)) F)

def OriginalMarkedUniversalComparison : Prop :=
  e.hom ≫ pullback.snd (structureMorphism (universalCurve R)) F = A.hom ∧
  A.one ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R))
    (yOriginSection (universalCurve R)) (yOriginSection_over (universalCurve R)) F ∧
  P.1 ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R))
    (universalMarkedPresentation R).firstSection (affineAlgSection_over (universalCurve R) _) F ∧
  Q.1 ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R))
    (universalMarkedPresentation R).secondSection (affineAlgSection_over (universalCurve R) _) F

theorem originalMarkedUniversalComparison_cartesian
    (h : A.OriginalMarkedUniversalComparison P Q F e) :
    IsPullback (e.hom ≫ pullback.fst (structureMorphism (universalCurve R)) F)
      A.hom (structureMorphism (universalCurve R)) F := by
  apply (IsPullback.of_hasPullback (structureMorphism (universalCurve R)) F).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom,Category.comp_id]
  · simpa only [Iso.refl_hom,Category.comp_id] using! h.1
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]

theorem originalMarkedUniversalComparison_sections
    (h : A.OriginalMarkedUniversalComparison P Q F e) :
    A.one ≫ (e.hom ≫ pullback.fst (structureMorphism (universalCurve R)) F) = F ≫ yOriginSection (universalCurve R) ∧
    P.1 ≫ (e.hom ≫ pullback.fst (structureMorphism (universalCurve R)) F) = F ≫ (universalMarkedPresentation R).firstSection ∧
    Q.1 ≫ (e.hom ≫ pullback.fst (structureMorphism (universalCurve R)) F) = F ≫ (universalMarkedPresentation R).secondSection := by
  refine ⟨?_,?_,?_⟩
  · rw [← Category.assoc,h.2.1,sectionBaseChangeLift_fst]
  · rw [← Category.assoc,h.2.2.1,sectionBaseChangeLift_fst]
  · rw [← Category.assoc,h.2.2.2,sectionBaseChangeLift_fst]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedUniversalComparison_cartesian
#print axioms VasiuICM.AbelianSchemeCore.originalMarkedUniversalComparison_sections

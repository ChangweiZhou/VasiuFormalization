import RequestProject.Vasiu.OriginalMarkedUniversalFamilyIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Fixed-ground exact comparison predicate and actual Cartesian readbacks for competing
original marked universal-family isomorphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (A : AbelianSchemeCore (Spec (.of T)))
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R0)))
    (e : A.carrier ≅ pullback (structureMorphism (universalCurve R0)) F)

def OriginalGroundMarkedUniversalComparison : Prop :=
  e.hom ≫ pullback.snd (structureMorphism (universalCurve R0)) F = A.hom ∧
  A.one ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R0))
    (yOriginSection (universalCurve R0)) (yOriginSection_over (universalCurve R0)) F ∧
  P.1 ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R0))
    (universalMarkedPresentation R0).firstSection (affineAlgSection_over (universalCurve R0) _) F ∧
  Q.1 ≫ e.hom = sectionBaseChangeLift (structureMorphism (universalCurve R0))
    (universalMarkedPresentation R0).secondSection (affineAlgSection_over (universalCurve R0) _) F

theorem originalGroundMarkedUniversalComparison_cartesian
    (h : OriginalGroundMarkedUniversalComparison R0 A P Q F e) :
    IsPullback (e.hom ≫ pullback.fst (structureMorphism (universalCurve R0)) F)
      A.hom (structureMorphism (universalCurve R0)) F := by
  apply (IsPullback.of_hasPullback (structureMorphism (universalCurve R0)) F).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom,Category.comp_id]
  · simpa only [Iso.refl_hom,Category.comp_id] using! h.1
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]

theorem originalGroundMarkedUniversalComparison_sections
    (h : OriginalGroundMarkedUniversalComparison R0 A P Q F e) :
    A.one ≫ (e.hom ≫ pullback.fst (structureMorphism (universalCurve R0)) F) = F ≫ yOriginSection (universalCurve R0) ∧
    P.1 ≫ (e.hom ≫ pullback.fst (structureMorphism (universalCurve R0)) F) = F ≫ (universalMarkedPresentation R0).firstSection ∧
    Q.1 ≫ (e.hom ≫ pullback.fst (structureMorphism (universalCurve R0)) F) = F ≫ (universalMarkedPresentation R0).secondSection := by
  refine ⟨?_,?_,?_⟩
  · rw [← Category.assoc,h.2.1,sectionBaseChangeLift_fst]
  · rw [← Category.assoc,h.2.2.1,sectionBaseChangeLift_fst]
  · rw [← Category.assoc,h.2.2.2,sectionBaseChangeLift_fst]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalGroundMarkedUniversalComparison_cartesian
#print axioms VasiuICM.AbelianSchemeCore.originalGroundMarkedUniversalComparison_sections

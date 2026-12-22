import RequestProject.Vasiu.OriginalMarkedGlobalClassifier
import RequestProject.Vasiu.MarkedClassifierCanonicalFamilyIso
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCoefficientSections
import RequestProject.Vasiu.WeierstrassCubicCoefficientOrigins

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original marked abelian curves produce a spectral cover, the actual global
classifier, and marked Cartesian maps to the original universal family.
Overlap compatibility and global carrier gluing are separate consumers. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM
namespace StandardModularIntegralLevelThree
open WeierstrassCubic

theorem exists_markedClassifier_cartesianMap
    (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (M : MarkedPresentation T) :
    ∃ d : projectiveScheme M.curve ⟶ projectiveScheme (universalCurve R),
      IsPullback d (structureMorphism M.curve) (structureMorphism (universalCurve R))
        (markedClassifierMorphism R M) ∧
      yOriginSection M.curve ≫ d = markedClassifierMorphism R M ≫ yOriginSection (universalCurve R) ∧
      M.firstSection ≫ d = markedClassifierMorphism R M ≫ (universalMarkedPresentation R).firstSection ∧
      M.secondSection ≫ d = markedClassifierMorphism R M ≫ (universalMarkedPresentation R).secondSection := by
  let phi := markedClassifyingMap R M.curve M.unit_condition M.marking M.isLevel
  obtain ⟨e,he,h0,h1,h2,H⟩ := exists_markedClassifier_familyIso R M
  refine ⟨e.hom ≫ projectiveCoefficientMap (universalCurve R) phi.toRingHom,H,?_,?_,?_⟩
  · rw [← Category.assoc,h0]
    exact yOriginSection_projectiveCoefficientMap (universalCurve R) phi.toRingHom
  · rw [← Category.assoc,h1]
    exact (universalMarkedPresentation R).firstSection_coefficient phi.toRingHom
  · rw [← Category.assoc,h2]
    exact (universalMarkedPresentation R).secondSection_coefficient phi.toRingHom

end StandardModularIntegralLevelThree
namespace AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem exists_originalMarked_universalLocalData
    {R : Type} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : R)) :
    ∃ C : Scheme.AffineOpenCover.{0} (Spec (.of R)),
    ∃ F : Spec (.of R) ⟶ Spec (.of (CoordinateRing R)),
    ∃ f : ∀ i : C.I₀, pullback A.hom (C.f i) ⟶ projectiveScheme (universalCurve R),
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = 𝟙 _ ∧
      (∀ i, IsPullback (f i) (pullback.snd A.hom (C.f i))
        (structureMorphism (universalCurve R)) (C.f i ≫ F)) ∧
      (∀ i, sectionBaseChangeLift A.hom A.one A.one_hom (C.f i) ≫ f i =
        (C.f i ≫ F) ≫ yOriginSection (universalCurve R)) ∧
      (∀ i, sectionBaseChangeLift A.hom P.1 P.2 (C.f i) ≫ f i =
        (C.f i ≫ F) ≫ (universalMarkedPresentation R).firstSection) ∧
      (∀ i, sectionBaseChangeLift A.hom Q.1 Q.2 (C.f i) ≫ f i =
        (C.f i ≫ F) ≫ (universalMarkedPresentation R).secondSection) := by
  classical
  obtain ⟨C,M,e,he,h0,h1,h2,hF⟩ := A.exists_originalMarked_globalClassifier P Q hb h3
  letI : ∀ i, Algebra R (C.X i) := fun i => spectralStructureAlgebra (C.f i)
  obtain ⟨F,⟨hF,hbase⟩,_⟩ := hF
  choose d Hd hd0 hd1 hd2 using fun i => exists_markedClassifier_cartesianMap R (M i)
  refine ⟨C,F,(fun i => (e i).hom ≫ d i),hbase,?_,?_,?_,?_⟩
  · intro i
    rw [hF i]
    apply (Hd i).of_iso' (e i) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simp only [Iso.refl_hom,Category.comp_id]
    · simpa only [Iso.refl_hom,Category.comp_id] using! he i
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  · intro i
    have hsection : sectionBaseChangeLift A.hom A.one A.one_hom (C.f i) =
        (A.baseChange (C.f i)).one := by
      apply pullback.hom_ext
      · rw [sectionBaseChangeLift_fst,A.baseChange_one_comp_fst]
      · rw [sectionBaseChangeLift_snd,A.baseChange_one_comp_snd]
    rw [hsection,← Category.assoc,h0 i,hd0 i,hF i]
  · intro i
    rw [← Category.assoc,h1 i,hd1 i,hF i]
  · intro i
    rw [← Category.assoc,h2 i,hd2 i,hF i]

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.StandardModularIntegralLevelThree.exists_markedClassifier_cartesianMap
#print axioms VasiuICM.AbelianSchemeCore.exists_originalMarked_universalLocalData

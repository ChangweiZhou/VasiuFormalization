import RequestProject.Vasiu.OriginalMarkedGroundGlobalClassifier
import RequestProject.Vasiu.OriginalMarkedUniversalLocalData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original marked family over an actual R-algebra T produces local
Cartesian maps to the fixed-ground universal family over CoordinateRing R. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem exists_originalMarked_groundUniversalLocalData
    (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (A : AbelianSchemeCore (Spec (.of T))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : T)) :
    ∃ C : Scheme.AffineOpenCover.{0} (Spec (.of T)),
    ∃ F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R)),
    ∃ f : ∀ i : C.I₀, pullback A.hom (C.f i) ⟶ projectiveScheme (universalCurve R),
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = Spec.map (CommRingCat.ofHom (algebraMap R T)) ∧
      (∀ i, IsPullback (f i) (pullback.snd A.hom (C.f i))
        (structureMorphism (universalCurve R)) (C.f i ≫ F)) ∧
      (∀ i, sectionBaseChangeLift A.hom A.one A.one_hom (C.f i) ≫ f i =
        (C.f i ≫ F) ≫ yOriginSection (universalCurve R)) ∧
      (∀ i, sectionBaseChangeLift A.hom P.1 P.2 (C.f i) ≫ f i =
        (C.f i ≫ F) ≫ (universalMarkedPresentation R).firstSection) ∧
      (∀ i, sectionBaseChangeLift A.hom Q.1 Q.2 (C.f i) ≫ f i =
        (C.f i ≫ F) ≫ (universalMarkedPresentation R).secondSection) := by
  classical
  obtain ⟨C,M,e,he,h0,h1,h2,hF⟩ := exists_originalMarked_groundGlobalClassifier R A P Q hb h3
  letI : ∀ i, Algebra R (C.X i) := fun i => spectralStructureAlgebra (C.f i ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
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


end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalMarked_groundUniversalLocalData

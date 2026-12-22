import RequestProject.Vasiu.NativeSectionTranslationFormula
import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientAddition
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme

/-! The actual projective coefficient morphism intertwines native translations
whenever the section has its literal coefficient readback. Equivariance is
proved from the already constructed addition, not supplied as a group-iso premise. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (P : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (P' : SchemeHomOver (𝟙 (Spec (.of S))) (projectiveCommGroupScheme (W.map f)).hom)

theorem sectionTranslation_coefficient
    (hP : P'.val ≫ projectiveCoefficientMap W f = Spec.map (CommRingCat.ofHom f) ≫ P.val) :
    ((projectiveCommGroupScheme (W.map f)).sectionTranslationIso P').hom ≫
      projectiveCoefficientMap W f =
    projectiveCoefficientMap W f ≫ ((projectiveCommGroupScheme W).sectionTranslationIso P).hom := by
  have ho : P.val ≫ structureMorphism W = 𝟙 (Spec (.of R)) := P.property
  have ho' : P'.val ≫ structureMorphism (W.map f) = 𝟙 (Spec (.of S)) := P'.property
  rw [(projectiveCommGroupScheme (W.map f)).sectionTranslationIso_hom_formula P',
    (projectiveCommGroupScheme W).sectionTranslationIso_hom_formula P]
  let L' : projectiveScheme (W.map f) ⟶
      pullback (structureMorphism (W.map f)) (structureMorphism (W.map f)) :=
    pullback.lift (𝟙 _) (structureMorphism (W.map f) ≫ P'.val)
      (by simp only [Category.id_comp,Category.assoc,ho',Category.comp_id])
  let L : projectiveScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
    pullback.lift (𝟙 _) (structureMorphism W ≫ P.val)
      (by simp only [Category.id_comp,Category.assoc,ho,Category.comp_id])
  change (L' ≫ projectiveAddition (W.map f)) ≫ projectiveCoefficientMap W f =
    projectiveCoefficientMap W f ≫ (L ≫ projectiveAddition W)
  have hpair : L' ≫ projectiveSquareCoefficientMap W f = projectiveCoefficientMap W f ≫ L := by
    apply pullback.hom_ext
    · simp only [L',L,Category.assoc,projectiveSquareCoefficientMap_fst,
        pullback.lift_fst,pullback.lift_fst_assoc,Category.id_comp,Category.comp_id]
    · simp only [L',L,Category.assoc,projectiveSquareCoefficientMap_snd,pullback.lift_snd,pullback.lift_snd_assoc]
      rw [hP]
      simpa only [Category.assoc] using!
        congrArg (fun k => k ≫ P.val) (projectiveCoefficientMap_over W f).symm
  calc
    (L' ≫ projectiveAddition (W.map f)) ≫ projectiveCoefficientMap W f =
        L' ≫ (projectiveAddition (W.map f) ≫ projectiveCoefficientMap W f) := Category.assoc _ _ _
    _ = L' ≫ (projectiveSquareCoefficientMap W f ≫ projectiveAddition W) :=
      congrArg (L' ≫ ·) (projectiveAddition_coefficient W f)
    _ = (L' ≫ projectiveSquareCoefficientMap W f) ≫ projectiveAddition W :=
      (Category.assoc _ _ _).symm
    _ = (projectiveCoefficientMap W f ≫ L) ≫ projectiveAddition W :=
      congrArg (fun k => k ≫ projectiveAddition W) hpair
    _ = projectiveCoefficientMap W f ≫ (L ≫ projectiveAddition W) := Category.assoc _ _ _

#print axioms sectionTranslation_coefficient
end VasiuICM.WeierstrassCubic

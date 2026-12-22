import RequestProject.Vasiu.NativeGroupSectionTranslation
import RequestProject.Vasiu.WeierstrassCubicOriginPreservingAffineRestriction
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme

/-! The complement of each actual section of the native cubic is affine,
by native translation of the original origin-complement chart. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
  (projectiveCommGroupScheme W).hom)

@[reassoc] theorem origin_sectionTranslation :
    yOriginSection W ≫ ((projectiveCommGroupScheme W).sectionTranslationIso P).hom =
      P.val := by
  have h : η[(projectiveCommGroupScheme W).overObj] ≫
      (GrpObj.mulRight (schemeHomOverToOverHom P)).hom =
      schemeHomOverToOverHom P := by
    have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of R)))) =
        𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of R)))) := Subsingleton.elim _ _
    have ho : (1 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶
        (projectiveCommGroupScheme W).overObj) = η[_] := by
      rw [CategoryTheory.Hom.one_def, hu, Category.id_comp]
    simp [GrpObj.mulRight, ← CategoryTheory.Hom.mul_def, MonObj.comp_mul, hu, ← ho]
  exact congrArg
    (fun f : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶
      (projectiveCommGroupScheme W).overObj => f.left) h

def sectionComplementAffineOpen : (projectiveScheme W).Opens :=
  ((projectiveCommGroupScheme W).sectionTranslationIso P).inv ⁻¹ᵁ
    (affineChartInclusion W).opensRange

theorem sectionComplementAffineOpen_isAffine :
    IsAffineOpen (sectionComplementAffineOpen W P) := by
  apply IsAffineOpen.preimage_of_isIso
  exact isAffineOpen_opensRange (affineChartInclusion W)

theorem sectionComplementAffineOpen_mem (x : projectiveScheme W) :
    x ∈ sectionComplementAffineOpen W P ↔ x ∉ Set.range P.val := by
  let e := (projectiveCommGroupScheme W).sectionTranslationIso P
  have he : yOriginSection W ≫ e.hom = P.val := origin_sectionTranslation W P
  have hi : P.val ≫ e.inv = yOriginSection W := by
    rw [← he, Category.assoc, e.hom_inv_id]
    exact Category.comp_id (yOriginSection W)
  change e.inv x ∈ (affineChartInclusion W).opensRange ↔ _
  rw [mem_affineChart_iff_not_mem_origin_range]
  apply not_congr
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s, ?_⟩
    calc P.val s = e.hom (yOriginSection W s) := by
           exact (congrArg (fun f : Spec (CommRingCat.of R) ⟶ projectiveScheme W => f s) he).symm
         _ = e.hom (e.inv x) := congrArg e.hom hs
         _ = x := congrArg (fun f : projectiveScheme W ⟶ projectiveScheme W => f x) e.inv_hom_id
  · rintro ⟨s,hs⟩
    refine ⟨s, ?_⟩
    calc yOriginSection W s = e.inv (P.val s) := by
           exact (congrArg (fun f : Spec (CommRingCat.of R) ⟶ projectiveScheme W => f s) hi).symm
         _ = e.inv x := congrArg e.inv hs

#print axioms origin_sectionTranslation
#print axioms sectionComplementAffineOpen_isAffine
#print axioms sectionComplementAffineOpen_mem
end VasiuICM.WeierstrassCubic

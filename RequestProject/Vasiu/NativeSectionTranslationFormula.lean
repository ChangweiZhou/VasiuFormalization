import RequestProject.Vasiu.NativeCommutativeTranslationOperations

/-! Literal scheme formula for native right translation, retaining the
original group law and its actual structural morphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (.of R)))
variable (P : SchemeHomOver (𝟙 (Spec (.of R))) G.hom)

theorem sectionTranslationIso_hom_formula :
    (G.sectionTranslationIso P).hom =
      pullback.lift (𝟙 G.carrier) (G.hom ≫ P.val)
        (by simp only [Category.id_comp,Category.assoc,P.property,Category.comp_id]) ≫ G.mul := by
  have h := native_comp_mulRight (𝟙 G.overObj) (schemeHomOverToOverHom P)
  have hh := congrArg (fun k : G.overObj ⟶ G.overObj => k.left) h
  change (𝟙 G.carrier) ≫ (G.sectionTranslationIso P).hom =
    pullback.lift (𝟙 G.carrier) (G.hom ≫ P.val)
      (by simp only [Category.id_comp,Category.assoc,P.property,Category.comp_id]) ≫ G.mul at hh
  simpa only [Category.id_comp] using! hh

#print axioms sectionTranslationIso_hom_formula
end VasiuICM.CommGroupSchemeOver

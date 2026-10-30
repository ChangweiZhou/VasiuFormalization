import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant

/-! Literal translation naturality for actual native group homomorphisms. -/
noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G H : C} [GrpObj G] [GrpObj H]

theorem native_mulRight_comp_hom (f : G ⟶ H) [IsMonHom f]
    (a : 𝟙_ C ⟶ G) (b : 𝟙_ C ⟶ H) (hab : a ≫ f = b) :
    (GrpObj.mulRight a).hom ≫ f = f ≫ (GrpObj.mulRight b).hom := by
  have ht := native_comp_mulRight (𝟙 G) a
  rw [Category.id_comp] at ht
  rw [ht,MonObj.mul_comp,Category.id_comp,Category.assoc,hab,native_comp_mulRight]

namespace CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
theorem sectionTranslation_comp_hom (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (P : SchemeHomOver (𝟙 S) G.hom) (Q : SchemeHomOver (𝟙 S) H.hom)
    (hPQ : schemeHomOverToOverHom P ≫ f = schemeHomOverToOverHom Q) :
    (G.sectionTranslationIso P).hom ≫ f.left = f.left ≫ (H.sectionTranslationIso Q).hom :=
  congrArg (fun a : G.overObj ⟶ H.overObj => a.left)
    (native_mulRight_comp_hom f (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q) hPQ)
end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.native_mulRight_comp_hom
#print axioms VasiuICM.CommGroupSchemeOver.sectionTranslation_comp_hom

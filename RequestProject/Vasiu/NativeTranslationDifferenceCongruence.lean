import RequestProject.Vasiu.NativeCommutativeTranslationOperations

/-! Equality of an arbitrary-test difference with a pulled-back section
forces equality after an invariant map. This is a native morphism argument,
not a statement restricted to geometric points. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)
variable {Z : Scheme.{u}} (f : G.carrier ⟶ Z)
variable (P : SchemeHomOver (𝟙 S) G.hom)

theorem native_difference_label_congruence
    (hf : (G.sectionTranslationIso P).hom ≫ f = f)
    {U : Over S} (x y : U ⟶ G.overObj)
    (hd : (x*y⁻¹).left = U.hom ≫ P.val) :
    x.left ≫ f = y.left ≫ f := by
  have hdo : x*y⁻¹ = toUnit U ≫ schemeHomOverToOverHom P := by
    apply Over.OverMorphism.ext
    exact hd
  have ht : y ≫ (GrpObj.mulRight (schemeHomOverToOverHom P)).hom = x := by
    rw [native_comp_mulRight, ← hdo]
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  have ht' := congrArg (fun k : U ⟶ G.overObj => k.left) ht
  change y.left ≫ (G.sectionTranslationIso P).hom = x.left at ht'
  rw [← ht', Category.assoc, hf]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.native_difference_label_congruence

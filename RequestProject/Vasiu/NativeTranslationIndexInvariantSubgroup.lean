import RequestProject.Vasiu.NativeTwoGeneratorTranslationInvariant
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The literal subgroup of finite indices whose represented translations
fix an arbitrary scheme morphism. Closure membership supplies invariance;
no geometric-point or cardinality criterion is used. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)
variable {Z : Scheme.{u}} (f : G.carrier ⟶ Z)

theorem native_translation_one_invariant :
    (GrpObj.mulRight (1 : 𝟙_ (Over S) ⟶ G.overObj)).hom.left ≫ f = f := by
  have h := congrArg (fun k : G.overObj ⟶ G.overObj => k.left)
    (native_mulRight_hom_one (G := G.overObj))
  change (GrpObj.mulRight (1 : 𝟙_ (Over S) ⟶ G.overObj)).hom.left = 𝟙 _ at h
  rw [h, Category.id_comp]

theorem native_translation_inv_invariant (a : 𝟙_ (Over S) ⟶ G.overObj)
    (ha : (GrpObj.mulRight a).hom.left ≫ f = f) :
    (GrpObj.mulRight a⁻¹).hom.left ≫ f = f := by
  have hm := congrArg (fun k : G.overObj ⟶ G.overObj => k.left)
    (native_mulRight_hom_mul a⁻¹ a)
  change (GrpObj.mulRight a⁻¹).hom.left ≫ (GrpObj.mulRight a).hom.left =
    (GrpObj.mulRight (a⁻¹*a)).hom.left at hm
  calc
    (GrpObj.mulRight a⁻¹).hom.left ≫ f =
        (GrpObj.mulRight a⁻¹).hom.left ≫ ((GrpObj.mulRight a).hom.left ≫ f) := by rw [ha]
    _ = (GrpObj.mulRight (a⁻¹*a)).hom.left ≫ f := by rw [← Category.assoc, hm]
    _ = f := by rw [inv_mul_cancel]; exact G.native_translation_one_invariant f

variable {I : Type u} [AddGroup I]

def nativeTranslationIndexInvariantSubgroup
    (F : Multiplicative I →* (𝟙_ (Over S) ⟶ G.overObj)) : AddSubgroup I where
  carrier := {z | (GrpObj.mulRight (F (Multiplicative.ofAdd z))).hom.left ≫ f = f}
  zero_mem' := by
    change (GrpObj.mulRight (F 1)).hom.left ≫ f = f
    rw [map_one]
    exact G.native_translation_one_invariant f
  add_mem' := by
    intro a b ha hb
    change (GrpObj.mulRight (F (Multiplicative.ofAdd a * Multiplicative.ofAdd b))).hom.left ≫ f = f
    rw [map_mul]
    exact G.native_translation_mul_invariant f _ _ ha hb
  neg_mem' := by
    intro a ha
    change (GrpObj.mulRight (F ((Multiplicative.ofAdd a)⁻¹))).hom.left ≫ f = f
    rw [map_inv]
    exact G.native_translation_inv_invariant f _ ha

theorem native_translation_of_mem_twoGeneratorSpan
    (F : Multiplicative I →* (𝟙_ (Over S) ⟶ G.overObj)) (a b z : I)
    (ha : (GrpObj.mulRight (F (Multiplicative.ofAdd a))).hom.left ≫ f = f)
    (hb : (GrpObj.mulRight (F (Multiplicative.ofAdd b))).hom.left ≫ f = f)
    (hz : z ∈ AddSubgroup.closure ({a,b} : Set I)) :
    (GrpObj.mulRight (F (Multiplicative.ofAdd z))).hom.left ≫ f = f := by
  have hle : AddSubgroup.closure ({a,b} : Set I) ≤ G.nativeTranslationIndexInvariantSubgroup f F := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · have hx' : x = b := Set.mem_singleton_iff.mp hx
      subst x
      exact hb
  exact hle hz

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.native_translation_of_mem_twoGeneratorSpan

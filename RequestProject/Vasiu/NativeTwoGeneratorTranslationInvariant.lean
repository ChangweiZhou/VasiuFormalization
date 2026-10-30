import RequestProject.Vasiu.NativeCommutativeTranslationOperations
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Invariance under two actual native translations implies invariance under
every natural-power linear combination. No torsion or geometric-point
hypothesis is needed for this elementary first step. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)
variable {Z : Scheme.{u}} (f : G.carrier ⟶ Z)

include f in
theorem native_translation_mul_invariant
    (a b : 𝟙_ (Over S) ⟶ G.overObj)
    (ha : (GrpObj.mulRight a).hom.left ≫ f = f)
    (hb : (GrpObj.mulRight b).hom.left ≫ f = f) :
    (GrpObj.mulRight (a*b)).hom.left ≫ f = f := by
  have hm := congrArg (fun k : G.overObj ⟶ G.overObj => k.left)
    (native_mulRight_hom_mul a b)
  change (GrpObj.mulRight a).hom.left ≫ (GrpObj.mulRight b).hom.left =
    (GrpObj.mulRight (a*b)).hom.left at hm
  rw [← hm, Category.assoc, hb, ha]

include f in
theorem native_translation_pow_invariant
    (a : 𝟙_ (Over S) ⟶ G.overObj)
    (ha : (GrpObj.mulRight a).hom.left ≫ f = f) (k : ℕ) :
    (GrpObj.mulRight (a^k)).hom.left ≫ f = f := by
  induction k with
  | zero =>
      have h := congrArg (fun k : G.overObj ⟶ G.overObj => k.left)
        (native_mulRight_hom_one (G := G.overObj))
      change (GrpObj.mulRight (1 : 𝟙_ (Over S) ⟶ G.overObj)).hom.left = 𝟙 _ at h
      rw [pow_zero, h, Category.id_comp]
  | succ k ih =>
      rw [pow_succ]
      exact G.native_translation_mul_invariant f (a^k) a ih ha

variable {R : Type u} [CommRing R]
variable (H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (F : H.carrier ⟶ T)
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) H.hom)

include F in
theorem native_translation_linComb_invariant
    (hP : (H.sectionTranslationIso P).hom ≫ F = F)
    (hQ : (H.sectionTranslationIso Q).hom ≫ F = F) (a b : ℕ) :
    (H.sectionTranslationIso
      (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b)).hom ≫ F = F := by
  change (GrpObj.mulRight (schemeHomOverToOverHom
    (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b))).hom.left ≫ F = F
  have he : schemeHomOverToOverHom
      (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b) =
      (schemeHomOverToOverHom P)^a * (schemeHomOverToOverHom Q)^b :=
    H.toAnthropicRelativeGroupLaw_linComb (𝟙 _) P Q a b
  exact (congrArg (fun k : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ H.overObj =>
    (GrpObj.mulRight k).hom.left ≫ F) he).trans
    (H.native_translation_mul_invariant F _ _
    (H.native_translation_pow_invariant F (schemeHomOverToOverHom P) hP a)
    (H.native_translation_pow_invariant F (schemeHomOverToOverHom Q) hQ b))

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.native_translation_mul_invariant
#print axioms VasiuICM.CommGroupSchemeOver.native_translation_pow_invariant
#print axioms VasiuICM.CommGroupSchemeOver.native_translation_linComb_invariant

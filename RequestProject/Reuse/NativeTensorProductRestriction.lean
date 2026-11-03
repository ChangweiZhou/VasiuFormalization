import RequestProject.Vasiu.OriginalProductBaseChangeComparison
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {U : Scheme.{u}} (j : U ⟶ Spec (.of A))
def tensorProductRestrictionIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] B)))) j ≅
      pullback (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B))) j :=
  asIso (pullback.map _ _ _ _ (pullbackSpecIso A B B).inv (𝟙 U)
    (𝟙 (Spec (.of A))) (by
      simp only [Category.comp_id]
      rw [← pullbackSpecIso_hom_base A B B, Iso.inv_hom_id_assoc]) (by simp))
@[reassoc] theorem tensorProductRestrictionIso_fst :
    (tensorProductRestrictionIso A B j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pullbackSpecIso A B B).inv := by
  simp [tensorProductRestrictionIso]
@[reassoc] theorem tensorProductRestrictionIso_snd :
    (tensorProductRestrictionIso A B j).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [tensorProductRestrictionIso]
variable {D : Scheme.{u}} (g : D ⟶ U)
variable (e : pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))) j ≅ D)
variable (he : e.inv ≫ pullback.snd _ _ = g)
def tensorProductOriginalComparison :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] B)))) j ≅ pullback g g :=
  tensorProductRestrictionIso A B j ≪≫
    originalProductBaseChangeComparison _ j g e he
@[reassoc] theorem tensorProductOriginalComparison_fst :
    (tensorProductOriginalComparison A B j g e he).hom ≫ pullback.fst g g ≫
      e.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B)) := by
  simp [tensorProductOriginalComparison, originalProductBaseChangeComparison_hom_fst_assoc,
    relativeProductBaseChangeLeft, Category.assoc, tensorProductRestrictionIso_fst_assoc]
@[reassoc] theorem tensorProductOriginalComparison_snd :
    (tensorProductOriginalComparison A B j g e he).hom ≫ pullback.snd g g ≫
      e.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom) := by
  simp [tensorProductOriginalComparison, originalProductBaseChangeComparison_hom_snd_assoc,
    relativeProductBaseChangeRight, Category.assoc, tensorProductRestrictionIso_fst_assoc]
@[reassoc] theorem tensorProductOriginalComparison_base :
    (tensorProductOriginalComparison A B j g e he).hom ≫ pullback.fst g g ≫ g =
      pullback.snd _ _ := by
  simp [tensorProductOriginalComparison, originalProductBaseChangeComparison_hom_structure,
    tensorProductRestrictionIso_snd]
end VasiuICM
#print axioms VasiuICM.tensorProductOriginalComparison
#print axioms VasiuICM.tensorProductOriginalComparison_fst
#print axioms VasiuICM.tensorProductOriginalComparison_snd
#print axioms VasiuICM.tensorProductOriginalComparison_base

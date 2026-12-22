import RequestProject.Reuse.NativeTensorCubeIso
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {U D : Scheme.{u}} (j : U ⟶ Spec (.of A)) (g : D ⟶ U)
variable (e : pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))) j ≅ D)
  (he : e.inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B))) j = g)
def tensorCubeRestrictionIso : pullback (Spec.map (CommRingCat.ofHom (R := A) (S := ((B ⊗[A] B) ⊗[A] B)) (algebraMap A ((B ⊗[A] B) ⊗[A] B)))) j ≅
    pullback (pullback.fst (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap A B)))) (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap A B))))) j :=
  asIso (pullback.map _ _ _ _ (tensorCubeSpecIso A B).inv (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id, Category.assoc] using! (tensorCubeSpecIso_inv_base A B).symm)
    (by simp))
@[reassoc] theorem tensorCubeRestrictionIso_fst :
    (tensorCubeRestrictionIso A B j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (tensorCubeSpecIso A B).inv := by simp [tensorCubeRestrictionIso]
@[reassoc] theorem tensorCubeRestrictionIso_snd :
    (tensorCubeRestrictionIso A B j).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [tensorCubeRestrictionIso]
def tensorCubeOriginalComparison : pullback (Spec.map (CommRingCat.ofHom (R := A) (S := ((B ⊗[A] B) ⊗[A] B)) (algebraMap A ((B ⊗[A] B) ⊗[A] B)))) j ≅ cubeOver g :=
  tensorCubeRestrictionIso A B j ≪≫ originalTripleBaseChangeComparison (Spec.map (CommRingCat.ofHom (algebraMap A B))) j g e he
@[reassoc] theorem tensorCubeOriginalComparison_first :
    (tensorCubeOriginalComparison A B j g e he).hom ≫ pullback.fst _ _ ≫
      pullback.fst g g ≫ e.inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B))) j =
      pullback.fst (Spec.map (CommRingCat.ofHom (R := A) (S := ((B ⊗[A] B) ⊗[A] B)) (algebraMap A ((B ⊗[A] B) ⊗[A] B)))) j ≫
        Spec.map (CommRingCat.ofHom (R := B ⊗[A] B) (S := (B ⊗[A] B) ⊗[A] B) (Algebra.TensorProduct.includeLeftRingHom :
          B ⊗[A] B →+* (B ⊗[A] B) ⊗[A] B)) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B)) := by
  simp [tensorCubeOriginalComparison, originalTripleBaseChangeComparison_hom_fst_assoc,
    originalProductBaseChangeComparison_hom_fst_assoc,
    relativeProductBaseChangeLeft, relativeFiberProductBaseChangeLeft,
    Category.assoc, tensorCubeRestrictionIso_fst_assoc, tensorCubeSpecIso_inv_fst_assoc]
@[reassoc] theorem tensorCubeOriginalComparison_second :
    (tensorCubeOriginalComparison A B j g e he).hom ≫ pullback.fst _ _ ≫
      pullback.snd g g ≫ e.inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B))) j =
      pullback.fst (Spec.map (CommRingCat.ofHom (R := A) (S := ((B ⊗[A] B) ⊗[A] B)) (algebraMap A ((B ⊗[A] B) ⊗[A] B)))) j ≫
        Spec.map (CommRingCat.ofHom (R := B ⊗[A] B) (S := (B ⊗[A] B) ⊗[A] B) (Algebra.TensorProduct.includeLeftRingHom :
          B ⊗[A] B →+* (B ⊗[A] B) ⊗[A] B)) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom) := by
  simp [tensorCubeOriginalComparison, originalTripleBaseChangeComparison_hom_fst_assoc,
    originalProductBaseChangeComparison_hom_snd_assoc,
    relativeProductBaseChangeRight, relativeFiberProductBaseChangeLeft,
    Category.assoc, tensorCubeRestrictionIso_fst_assoc, tensorCubeSpecIso_inv_fst_assoc]
@[reassoc] theorem tensorCubeOriginalComparison_third :
    (tensorCubeOriginalComparison A B j g e he).hom ≫ pullback.snd _ _ ≫
      e.inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B))) j =
      pullback.fst (Spec.map (CommRingCat.ofHom (R := A) (S := ((B ⊗[A] B) ⊗[A] B)) (algebraMap A ((B ⊗[A] B) ⊗[A] B)))) j ≫
        Spec.map (CommRingCat.ofHom (R := B) (S := (B ⊗[A] B) ⊗[A] B) (Algebra.TensorProduct.includeRight :
          B →ₐ[A] (B ⊗[A] B) ⊗[A] B).toRingHom) := by
  simp [tensorCubeOriginalComparison, originalTripleBaseChangeComparison_hom_snd_assoc,
    relativeFiberProductBaseChangeRight, Category.assoc,
    tensorCubeRestrictionIso_fst_assoc, tensorCubeSpecIso_inv_snd]
@[reassoc] theorem tensorCubeOriginalComparison_base :
    (tensorCubeOriginalComparison A B j g e he).hom ≫ pullback.fst _ _ ≫
      pullback.fst g g ≫ g = pullback.snd (Spec.map (CommRingCat.ofHom (R := A) (S := ((B ⊗[A] B) ⊗[A] B)) (algebraMap A ((B ⊗[A] B) ⊗[A] B)))) j := by
  simp [tensorCubeOriginalComparison, originalTripleBaseChangeComparison_hom_fst_assoc,
    originalProductBaseChangeComparison_hom_structure, relativeFiberProductBaseChangeLeft,
    Category.assoc, tensorCubeRestrictionIso_snd]
end VasiuICM
#print axioms VasiuICM.tensorCubeOriginalComparison
#print axioms VasiuICM.tensorCubeOriginalComparison_first
#print axioms VasiuICM.tensorCubeOriginalComparison_second
#print axioms VasiuICM.tensorCubeOriginalComparison_third
#print axioms VasiuICM.tensorCubeOriginalComparison_base

import RequestProject.Reuse.NativeTensorProductRestriction
import RequestProject.Vasiu.OriginalTripleBaseChangeComparison
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "s" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "s₂" => Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] B)))
local notation "s₃" => Spec.map (CommRingCat.ofHom (algebraMap A ((B ⊗[A] B) ⊗[A] B)))
def tensorCubePairIso : cubeOver s ≅ pullback s₂ s :=
  asIso (pullback.map _ _ _ _ (pullbackSpecIso A B B).hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using! (pullbackSpecIso_hom_base A B B).symm)
    (by simp))
@[reassoc] theorem tensorCubePairIso_inv_fst :
    (tensorCubePairIso A B).inv ≫ pullback.fst _ _ =
      pullback.fst s₂ s ≫ (pullbackSpecIso A B B).inv := by
  apply (cancel_mono (pullbackSpecIso A B B).hom).1
  simp [tensorCubePairIso, Category.assoc]
@[reassoc] theorem tensorCubePairIso_inv_snd :
    (tensorCubePairIso A B).inv ≫ pullback.snd _ _ = pullback.snd s₂ s := by
  simp [tensorCubePairIso]
def tensorCubeSpecIso : cubeOver s ≅ Spec (.of ((B ⊗[A] B) ⊗[A] B)) :=
  tensorCubePairIso A B ≪≫ pullbackSpecIso A (B ⊗[A] B) B
@[reassoc] theorem tensorCubeSpecIso_inv_fst :
    (tensorCubeSpecIso A B).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        B ⊗[A] B →+* (B ⊗[A] B) ⊗[A] B)) ≫ (pullbackSpecIso A B B).inv := by
  simp [tensorCubeSpecIso, tensorCubePairIso_inv_fst, Category.assoc]
@[reassoc] theorem tensorCubeSpecIso_inv_snd :
    (tensorCubeSpecIso A B).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B →ₐ[A] (B ⊗[A] B) ⊗[A] B).toRingHom) := by
  simp [tensorCubeSpecIso, tensorCubePairIso_inv_snd, Category.assoc]
@[reassoc] theorem tensorCubeSpecIso_inv_base :
    (tensorCubeSpecIso A B).inv ≫ pullback.fst _ _ ≫ pullback.fst s s ≫ s = s₃ := by
  rw [tensorCubeSpecIso_inv_fst_assoc]
  simp only [← Category.assoc, pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
@[reassoc] theorem tensorCubeSpecIso_hom_base :
    (tensorCubeSpecIso A B).hom ≫ s₃ = pullback.fst _ _ ≫ pullback.fst s s ≫ s := by
  rw [← tensorCubeSpecIso_inv_base, Iso.hom_inv_id_assoc]
end VasiuICM
#print axioms VasiuICM.tensorCubePairIso
#print axioms VasiuICM.tensorCubePairIso_inv_fst
#print axioms VasiuICM.tensorCubePairIso_inv_snd
#print axioms VasiuICM.tensorCubeSpecIso
#print axioms VasiuICM.tensorCubeSpecIso_inv_fst
#print axioms VasiuICM.tensorCubeSpecIso_inv_snd
#print axioms VasiuICM.tensorCubeSpecIso_inv_base
#print axioms VasiuICM.tensorCubeSpecIso_hom_base

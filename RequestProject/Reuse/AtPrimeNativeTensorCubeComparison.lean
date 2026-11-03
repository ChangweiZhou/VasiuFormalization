import RequestProject.Reuse.NativeTensorCubeRestriction
import RequestProject.Reuse.AtPrimeNativeGlobalSpecComparison
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]
def atPrimeNativeTensorCubeComparison :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).toScheme ≅ cubeOver g := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact (pullbackRestrictIsoRestrict (Spec.map (CommRingCat.ofHom (R := Localization.AtPrime q) (S := ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap (Localization.AtPrime q) ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))))) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y)).symm ≪≫
    tensorCubeOriginalComparison (Localization.AtPrime q) Γ(D,⊤) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g (atPrimeNativeGlobalSpecComparison R q x y g).symm (atPrimeNativeGlobalSpecComparison_snd R q x y g)
@[reassoc] theorem atPrimeNativeTensorCubeComparison_first :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorCubeComparison R q x y g).hom ≫ pullback.fst _ _ ≫ pullback.fst g g ≫ D.toSpecΓ =
      (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤) →+* ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)))) ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) →+* Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤))) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have h := tensorCubeOriginalComparison_first (Localization.AtPrime q) Γ(D,⊤) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g (atPrimeNativeGlobalSpecComparison R q x y g).symm (atPrimeNativeGlobalSpecComparison_snd R q x y g)
  have hf : (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q) Γ(D,⊤)))) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι = D.toSpecΓ :=
    atPrimeNativeGlobalSpecComparison_fst R q x y g
  rw [Iso.symm_inv, hf] at h
  simp only [atPrimeNativeTensorCubeComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    h, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rfl
@[reassoc] theorem atPrimeNativeTensorCubeComparison_second :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorCubeComparison R q x y g).hom ≫ pullback.fst _ _ ≫ pullback.snd g g ≫ D.toSpecΓ =
      (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤) →+* ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)))) ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have h := tensorCubeOriginalComparison_second (Localization.AtPrime q) Γ(D,⊤) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g (atPrimeNativeGlobalSpecComparison R q x y g).symm (atPrimeNativeGlobalSpecComparison_snd R q x y g)
  have hf : (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q) Γ(D,⊤)))) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι = D.toSpecΓ :=
    atPrimeNativeGlobalSpecComparison_fst R q x y g
  rw [Iso.symm_inv, hf] at h
  simp only [atPrimeNativeTensorCubeComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    h, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rfl
@[reassoc] theorem atPrimeNativeTensorCubeComparison_third :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorCubeComparison R q x y g).hom ≫ pullback.snd _ _ ≫ D.toSpecΓ =
      (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))).toRingHom) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have h := tensorCubeOriginalComparison_third (Localization.AtPrime q) Γ(D,⊤) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g (atPrimeNativeGlobalSpecComparison R q x y g).symm (atPrimeNativeGlobalSpecComparison_snd R q x y g)
  have hf : (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q) Γ(D,⊤)))) (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι = D.toSpecΓ :=
    atPrimeNativeGlobalSpecComparison_fst R q x y g
  rw [Iso.symm_inv, hf] at h
  simp only [atPrimeNativeTensorCubeComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    h, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rfl
@[reassoc] theorem atPrimeNativeTensorCubeComparison_base :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorCubeComparison R q x y g).hom ≫ pullback.fst _ _ ≫ pullback.fst g g ≫ g =
      (Spec.map (CommRingCat.ofHom (R := Localization.AtPrime q) (S := ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap (Localization.AtPrime q) ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))))) ∣_ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  simp only [atPrimeNativeTensorCubeComparison, Iso.trans_hom, Category.assoc,
    tensorCubeOriginalComparison_base, Iso.symm_hom, morphismRestrict]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeTensorCubeComparison
#print axioms VasiuICM.atPrimeNativeTensorCubeComparison_first
#print axioms VasiuICM.atPrimeNativeTensorCubeComparison_second
#print axioms VasiuICM.atPrimeNativeTensorCubeComparison_third
#print axioms VasiuICM.atPrimeNativeTensorCubeComparison_base

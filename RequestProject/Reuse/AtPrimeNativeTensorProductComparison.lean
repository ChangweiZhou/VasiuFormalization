import RequestProject.Reuse.NativeTensorProductRestriction
import RequestProject.Reuse.AtPrimeNativeGlobalSpecComparison
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]
def atPrimeNativeTensorProductComparison :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (pairOpen (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)))
      (algebraMap _ _ x) (algebraMap _ _ y)).toScheme ≅ pullback g g := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q))
    (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) ⊤
  exact (pullbackRestrictIsoRestrict
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q)
      (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)))))
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y)).symm ≪≫
  tensorProductOriginalComparison (Localization.AtPrime q) Γ(D,⊤)
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g
    (atPrimeNativeGlobalSpecComparison R q x y g).symm
    (atPrimeNativeGlobalSpecComparison_snd R q x y g)
@[reassoc] theorem atPrimeNativeTensorProductComparison_fst :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorProductComparison R q x y g).hom ≫ pullback.fst g g ≫ D.toSpecΓ =
      (pairOpen (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)))
        (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(D,⊤) →+* Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤))) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q))
    (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) ⊤
  have h := tensorProductOriginalComparison_fst (Localization.AtPrime q) Γ(D,⊤)
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g
    (atPrimeNativeGlobalSpecComparison R q x y g).symm
    (atPrimeNativeGlobalSpecComparison_snd R q x y g)
  have hf : (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q) Γ(D,⊤))))
        (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι = D.toSpecΓ :=
    atPrimeNativeGlobalSpecComparison_fst R q x y g
  rw [Iso.symm_inv, hf] at h
  simp only [atPrimeNativeTensorProductComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    h, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rfl
@[reassoc] theorem atPrimeNativeTensorProductComparison_snd :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorProductComparison R q x y g).hom ≫ pullback.snd g g ≫ D.toSpecΓ =
      (pairOpen (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)))
        (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q))
    (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) ⊤
  have h := tensorProductOriginalComparison_snd (Localization.AtPrime q) Γ(D,⊤)
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι g
    (atPrimeNativeGlobalSpecComparison R q x y g).symm
    (atPrimeNativeGlobalSpecComparison_snd R q x y g)
  have hf : (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q) Γ(D,⊤))))
        (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι = D.toSpecΓ :=
    atPrimeNativeGlobalSpecComparison_fst R q x y g
  rw [Iso.symm_inv, hf] at h
  simp only [atPrimeNativeTensorProductComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    h, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rfl
@[reassoc] theorem atPrimeNativeTensorProductComparison_base :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (atPrimeNativeTensorProductComparison R q x y g).hom ≫ pullback.fst g g ≫ g =
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime q)
        (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤))))) ∣_
        (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q))
    (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) ⊤
  simp only [atPrimeNativeTensorProductComparison, Iso.trans_hom, Category.assoc,
    tensorProductOriginalComparison_base, Iso.symm_hom, morphismRestrict]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeTensorProductComparison
#print axioms VasiuICM.atPrimeNativeTensorProductComparison_fst
#print axioms VasiuICM.atPrimeNativeTensorProductComparison_snd
#print axioms VasiuICM.atPrimeNativeTensorProductComparison_base

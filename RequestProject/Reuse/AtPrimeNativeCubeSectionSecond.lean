import RequestProject.Reuse.AtPrimeNativeCubeSections
import RequestProject.Reuse.NativeProductSectionReadback
import RequestProject.Reuse.FlatAlgebraPairScalarRecovery
import RequestProject.Reuse.AtPrimeNativeGlobalSectionsFree
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]
theorem atPrimeNativeCubeSectionMap_second :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    CommRingCat.ofHom (R := Γ(D,⊤)) (S := ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) ((Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤) →+* ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))).comp ((Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom)) ≫
      CommRingCat.ofHom (atPrimeNativeCubeSectionMap R q x y g) = (pullback.fst _ _ ≫ pullback.snd g g).appTop := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have hw : (atPrimeNativeTensorCubeComparison R q x y g).hom ≫ (pullback.fst _ _ ≫ pullback.snd g g) ≫ D.toSpecΓ =
      (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι ≫ Spec.map (CommRingCat.ofHom (R := Γ(D,⊤)) (S := ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) ((Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤) →+* ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))).comp ((Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom))) := by
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using!
      (atPrimeNativeTensorCubeComparison_second R q x y g)
  have hread := nativeProductSectionReadback (B := CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)))
    (Z := (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).toScheme) (P := cubeOver g) (D := D)
    (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι (atPrimeNativeTensorCubeComparison R q x y g) (pullback.fst _ _ ≫ pullback.snd g g) (CommRingCat.ofHom (R := Γ(D,⊤)) (S := ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) ((Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤) →+* ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))).comp ((Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom))) hw
  exact hread
end VasiuICM
#print axioms VasiuICM.atPrimeNativeCubeSectionMap_second

import RequestProject.Reuse.AtPrimeNativeTensorProductComparison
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
def atPrimeNativeProductSectionMap :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) →+* Γ(pullback g g,⊤) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact (((Scheme.ΓSpecIso (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)))).inv) ≫
    (pairOpen (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι.appTop ≫
    (atPrimeNativeTensorProductComparison R q x y g).inv.appTop).hom

theorem atPrimeNativeProductSectionMap_left :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(D,⊤) →+* Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ≫
      CommRingCat.ofHom (atPrimeNativeProductSectionMap R q x y g) = (pullback.fst g g).appTop := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact nativeProductSectionReadback _ (atPrimeNativeTensorProductComparison R q x y g)
    (pullback.fst g g) _ (atPrimeNativeTensorProductComparison_fst R q x y g)

theorem atPrimeNativeProductSectionMap_right :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Γ(D,⊤) →ₐ[Localization.AtPrime q] Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)).toRingHom ≫
      CommRingCat.ofHom (atPrimeNativeProductSectionMap R q x y g) = (pullback.snd g g).appTop := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact nativeProductSectionReadback _ (atPrimeNativeTensorProductComparison R q x y g)
    (pullback.snd g g) _ (atPrimeNativeTensorProductComparison_snd R q x y g)

theorem atPrimeNativeProductSectionMap_scalar :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    atPrimeNativeProductSectionMap R q x y g =
      ((atPrimeNativeTensorProductComparison R q x y g).inv.appTop).hom.comp
        (pairGlobalSectionMap (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)))
          (algebraMap _ _ x) (algebraMap _ _ y)) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  unfold atPrimeNativeProductSectionMap pairGlobalSectionMap nativeSpecSectionMap
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

theorem atPrimeNativeProductSectionMap_bijective [Flat g] [LocallyOfFinitePresentation g]
    [IsNoetherianRing (Localization.AtPrime q)]
    (hx : IsSMulRegular (Localization.AtPrime q) x)
    (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
    (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y}) :
    Function.Bijective (atPrimeNativeProductSectionMap R q x y g) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have hfree := atPrimeNativeGlobalSections_finite_free R q x y g hx hy hm
  letI : Module.Free (Localization.AtPrime q) Γ(D,⊤) := hfree.2
  rw [atPrimeNativeProductSectionMap_scalar]
  exact (ConcreteCategory.bijective_of_isIso (atPrimeNativeTensorProductComparison R q x y g).inv.appTop).comp
    (flatTensorPairGlobalSectionMap_bijective (Localization.AtPrime q) Γ(D,⊤) x y hx hy)
end VasiuICM
#print axioms VasiuICM.atPrimeNativeProductSectionMap
#print axioms VasiuICM.atPrimeNativeProductSectionMap_left
#print axioms VasiuICM.atPrimeNativeProductSectionMap_right
#print axioms VasiuICM.atPrimeNativeProductSectionMap_scalar
#print axioms VasiuICM.atPrimeNativeProductSectionMap_bijective

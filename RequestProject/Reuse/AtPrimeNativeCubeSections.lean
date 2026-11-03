import RequestProject.Reuse.AtPrimeNativeTensorCubeComparison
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
def atPrimeNativeCubeSectionMap :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)) →+* Γ(cubeOver g,⊤) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  exact ((Scheme.ΓSpecIso (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)))).inv ≫ (pairOpen (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)).ι.appTop ≫
    (atPrimeNativeTensorCubeComparison R q x y g).inv.appTop).hom
theorem atPrimeNativeCubeSectionMap_scalar :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens);
    atPrimeNativeCubeSectionMap R q x y g =
      (atPrimeNativeTensorCubeComparison R q x y g).inv.appTop.hom.comp
        (pairGlobalSectionMap (CommRingCat.of ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))) (algebraMap _ _ x) (algebraMap _ _ y)) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  unfold atPrimeNativeCubeSectionMap pairGlobalSectionMap nativeSpecSectionMap
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

theorem atPrimeNativeCubeSectionMap_bijective [Flat g] [LocallyOfFinitePresentation g]
    [IsNoetherianRing (Localization.AtPrime q)]
    (hx : IsSMulRegular (Localization.AtPrime q) x)
    (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
    (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y}) :
    Function.Bijective (atPrimeNativeCubeSectionMap R q x y g) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : D.Opens)
  have hfree := atPrimeNativeGlobalSections_finite_free R q x y g hx hy hm
  letI : Module.Free (Localization.AtPrime q) Γ(D,⊤) := hfree.2
  letI : Module.Flat (Localization.AtPrime q) (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) :=
    Module.Flat.trans (Localization.AtPrime q) Γ(D,⊤) (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤))
  letI : Module.Flat (Localization.AtPrime q) ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)) :=
    Module.Flat.trans (Localization.AtPrime q) (Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤))
  rw [atPrimeNativeCubeSectionMap_scalar]
  exact (ConcreteCategory.bijective_of_isIso (atPrimeNativeTensorCubeComparison R q x y g).inv.appTop).comp
    (flatAlgebraPairGlobalSectionEquiv (Localization.AtPrime q) ((Γ(D,⊤) ⊗[Localization.AtPrime q] Γ(D,⊤)) ⊗[Localization.AtPrime q] Γ(D,⊤)) x y hx hy).bijective
end VasiuICM
#print axioms VasiuICM.atPrimeNativeCubeSectionMap
#print axioms VasiuICM.atPrimeNativeCubeSectionMap_scalar
#print axioms VasiuICM.atPrimeNativeCubeSectionMap_bijective

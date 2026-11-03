import RequestProject.Reuse.AtPrimeNativeOperationSources
import RequestProject.Reuse.NativeSourceAffinizationExt
import RequestProject.Crystalline.GroupSchemeOver
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
def atPrimeNativeGroupCounit : Γ(G.carrier,⊤) →+* Localization.AtPrime q :=
  (pairGlobalSectionEquiv (CommRingCat.of (Localization.AtPrime q)) x y hx hy).symm.toRingHom.comp G.one.appTop.hom
def atPrimeNativeGroupOne : Spec (CommRingCat.of (Localization.AtPrime q)) ⟶ Spec Γ(G.carrier,⊤) :=
  (pairSourceAffinizationIso (CommRingCat.of (Localization.AtPrime q)) x y hx hy).hom ≫
    nativeGlobalSpecMorphism G.one

theorem atPrimeNativeGroupOne_counit :
    atPrimeNativeGroupOne R q x y G hx hy = Spec.map (CommRingCat.ofHom (atPrimeNativeGroupCounit R q x y G hx hy)) := by
  change Spec.map (CommRingCat.ofHom (pairGlobalSectionEquiv (CommRingCat.of (Localization.AtPrime q)) x y hx hy).symm.toRingHom) ≫
    Spec.map G.one.appTop = _
  rw [← Spec.map_comp]
  rfl
@[reassoc] theorem atPrimeNativeGroupOne_restriction :
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι ≫ atPrimeNativeGroupOne R q x y G hx hy =
      G.one ≫ G.carrier.toSpecΓ := by
  rw [atPrimeNativeGroupOne, ← Category.assoc, pairSourceAffinizationIso_restriction,
    nativeGlobalSpecMorphism_restriction]

theorem atPrimeNativeGroupOne_over :
    atPrimeNativeGroupOne R q x y G hx hy ≫
      nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) = 𝟙 _ := by
  apply nativeSourceAffinization_hom_ext
    (D := (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
    (X := Spec (CommRingCat.of (Localization.AtPrime q)))
    (Y := Spec (CommRingCat.of (Localization.AtPrime q)))
    (f := atPrimeNativeGroupOne R q x y G hx hy ≫
      nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
    (g := 𝟙 (Spec (CommRingCat.of (Localization.AtPrime q))))
    (pairSourceAffinizationIso (CommRingCat.of (Localization.AtPrime q)) x y hx hy)
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι
    (pairSourceAffinizationIso_restriction (CommRingCat.of (Localization.AtPrime q)) x y hx hy)
  rw [atPrimeNativeGroupOne_restriction_assoc, nativeGlobalToSpec_over,
    ← Category.assoc, G.one_hom, Category.id_comp, Category.comp_id]

def atPrimeNativeGroupAntipode : Γ(G.carrier,⊤) →+* Γ(G.carrier,⊤) := G.inv.appTop.hom
def atPrimeNativeGroupInv : Spec Γ(G.carrier,⊤) ⟶ Spec Γ(G.carrier,⊤) := nativeGlobalSpecMorphism G.inv

theorem atPrimeNativeGroupInv_antipode :
    atPrimeNativeGroupInv R q x y G = Spec.map (CommRingCat.ofHom (atPrimeNativeGroupAntipode R q x y G)) := rfl
@[reassoc] theorem atPrimeNativeGroupInv_restriction :
    G.carrier.toSpecΓ ≫ atPrimeNativeGroupInv R q x y G = G.inv ≫ G.carrier.toSpecΓ :=
  nativeGlobalSpecMorphism_restriction G.inv

theorem atPrimeNativeGroupInv_over :
    atPrimeNativeGroupInv R q x y G ≫
      nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) =
      nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) := by
  apply nativeGlobalSpecMorphism_over
  rw [← Category.assoc, G.inv_hom]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupCounit
#print axioms VasiuICM.atPrimeNativeGroupOne
#print axioms VasiuICM.atPrimeNativeGroupOne_counit
#print axioms VasiuICM.atPrimeNativeGroupOne_restriction
#print axioms VasiuICM.atPrimeNativeGroupOne_over
#print axioms VasiuICM.atPrimeNativeGroupAntipode
#print axioms VasiuICM.atPrimeNativeGroupInv
#print axioms VasiuICM.atPrimeNativeGroupInv_antipode
#print axioms VasiuICM.atPrimeNativeGroupInv_restriction
#print axioms VasiuICM.atPrimeNativeGroupInv_over

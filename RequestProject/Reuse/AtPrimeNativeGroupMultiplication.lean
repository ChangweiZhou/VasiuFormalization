import RequestProject.Reuse.AtPrimeNativeGroupUnitInverse
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
variable [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
def atPrimeNativeGroupComul :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : G.carrier.Opens);
    Γ(G.carrier,⊤) →+* (Γ(G.carrier,⊤) ⊗[Localization.AtPrime q] Γ(G.carrier,⊤)) :=
  (atPrimeNativeProductSectionEquiv R q x y G.hom hx hy hm).symm.toRingHom.comp G.mul.appTop.hom

def atPrimeNativeGroupMul :
    pullback
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)) ⟶
      Spec Γ(G.carrier,⊤) :=
  (atPrimeNativeProductAffinization R q x y G.hom hx hy hm).hom ≫ nativeGlobalSpecMorphism G.mul

theorem atPrimeNativeGroupMul_comul :
    letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : G.carrier.Opens);
    atPrimeNativeGroupMul R q x y G hx hy hm =
      (pullbackSpecIso (Localization.AtPrime q) Γ(G.carrier,⊤) Γ(G.carrier,⊤)).hom ≫
        Spec.map (CommRingCat.ofHom (atPrimeNativeGroupComul R q x y G hx hy hm)) := by
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) (⊤ : G.carrier.Opens)
  change ((pullbackSpecIso (Localization.AtPrime q) Γ(G.carrier,⊤) Γ(G.carrier,⊤)).hom ≫
    Spec.map (CommRingCat.ofHom (atPrimeNativeProductSectionEquiv R q x y G.hom hx hy hm).symm.toRingHom)) ≫
      Spec.map G.mul.appTop = _
  rw [Category.assoc, ← Spec.map_comp]
  rfl
@[reassoc] theorem atPrimeNativeGroupMul_restriction :
    atPrimeNativeProductToGlobal R q x y G.hom ≫ atPrimeNativeGroupMul R q x y G hx hy hm =
      G.mul ≫ G.carrier.toSpecΓ := by
  rw [atPrimeNativeGroupMul, ← Category.assoc, atPrimeNativeProductAffinization_restriction,
    nativeGlobalSpecMorphism_restriction]

theorem atPrimeNativeGroupMul_over :
    atPrimeNativeGroupMul R q x y G hx hy hm ≫
      nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) =
      pullback.fst _ _ ≫
        nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) := by
  apply nativeSourceAffinization_hom_ext
    (D := pullback G.hom G.hom)
    (X := pullback
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
      (nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι)))
    (Y := Spec (CommRingCat.of (Localization.AtPrime q)))
    (f := atPrimeNativeGroupMul R q x y G hx hy hm ≫ nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
    (g := pullback.fst _ _ ≫ nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))
    (atPrimeNativeProductAffinization R q x y G.hom hx hy hm)
    (atPrimeNativeProductToGlobal R q x y G.hom)
    (atPrimeNativeProductAffinization_restriction R q x y G.hom hx hy hm)
  rw [atPrimeNativeGroupMul_restriction_assoc, nativeGlobalToSpec_over]
  simp only [atPrimeNativeProductToGlobal, pullback.map, Category.assoc, pullback.lift_fst_assoc,
    nativeGlobalToSpec_over]
  rw [← Category.assoc, G.mul_hom, Category.assoc]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupComul
#print axioms VasiuICM.atPrimeNativeGroupMul
#print axioms VasiuICM.atPrimeNativeGroupMul_comul
#print axioms VasiuICM.atPrimeNativeGroupMul_restriction
#print axioms VasiuICM.atPrimeNativeGroupMul_over

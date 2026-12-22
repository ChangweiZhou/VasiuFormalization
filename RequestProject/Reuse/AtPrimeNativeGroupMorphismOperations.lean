import RequestProject.Reuse.AtPrimeNativeGroupMorphismPair
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G₁ G₂ : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
variable [IsFinite G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]
variable [IsNoetherianRing (Localization.AtPrime q)]
variable (hx : IsSMulRegular (Localization.AtPrime q) x)
variable (hy : IsSMulRegular (QuotSMulTop x (Localization.AtPrime q)) y)
variable (hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = Ideal.span {x,y})
variable (f : G₁.carrier ⟶ G₂.carrier) (hf : f ≫ G₂.hom = G₁.hom)
set_option quotPrecheck false in
local notation "j" => (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι
local notation "E₁" => atPrimeNativeGroupExtension R q x y G₁ hx hy hm
local notation "E₂" => atPrimeNativeGroupExtension R q x y G₂ hx hy hm
local notation "F" => nativeGlobalSpecMorphism f

theorem atPrimeNativeGroupMorphism_one (hOne : G₁.one ≫ f = G₂.one) :
    (E₁).one ≫ F = (E₂).one := by
  apply nativeSourceAffinization_hom_ext
    (D := (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
    (X := Spec (CommRingCat.of (Localization.AtPrime q)))
    (Y := Spec Γ(G₂.carrier,⊤))
    (f := (E₁).one ≫ F) (g := (E₂).one)
    (pairSourceAffinizationIso (CommRingCat.of (Localization.AtPrime q)) x y hx hy)
    j (pairSourceAffinizationIso_restriction (CommRingCat.of (Localization.AtPrime q)) x y hx hy)
  calc
    j ≫ (E₁).one ≫ F = G₁.one ≫ G₁.carrier.toSpecΓ ≫ F := by
      rw [← Category.assoc, atPrimeNativeGroupExtension_one_restriction, Category.assoc]
    _ = G₂.one ≫ G₂.carrier.toSpecΓ := by
      rw [nativeGlobalSpecMorphism_restriction, ← Category.assoc, hOne]
    _ = j ≫ (E₂).one := (atPrimeNativeGroupExtension_one_restriction R q x y G₂ hx hy hm).symm

theorem atPrimeNativeGroupMorphism_inv (hInv : G₁.inv ≫ f = f ≫ G₂.inv) :
    (E₁).inv ≫ F = F ≫ (E₂).inv := by
  apply nativeAffinization_hom_ext
  calc
    G₁.carrier.toSpecΓ ≫ (E₁).inv ≫ F = G₁.inv ≫ G₁.carrier.toSpecΓ ≫ F := by
      rw [← Category.assoc, atPrimeNativeGroupExtension_inv_restriction, Category.assoc]
    _ = f ≫ G₂.inv ≫ G₂.carrier.toSpecΓ := by
      rw [nativeGlobalSpecMorphism_restriction, ← Category.assoc, hInv, Category.assoc]
    _ = G₁.carrier.toSpecΓ ≫ F ≫ (E₂).inv := by
      rw [← atPrimeNativeGroupExtension_inv_restriction R q x y G₂ hx hy hm,
        ← Category.assoc, ← nativeGlobalSpecMorphism_restriction, Category.assoc]

theorem atPrimeNativeGroupMorphism_mul
    (hMul : G₁.mul ≫ f =
      pullback.map G₁.hom G₁.hom G₂.hom G₂.hom f f (𝟙 _)
        (by simpa using! hf.symm) (by simpa using! hf.symm) ≫ G₂.mul) :
    let hF := atPrimeNativeGroupMorphism_over R q x y G₁ G₂ f hf
    (E₁).mul ≫ F =
      pullback.map (E₁).hom (E₁).hom (E₂).hom (E₂).hom F F (𝟙 _)
        (by simpa using! hF.symm) (by simpa using! hF.symm) ≫ (E₂).mul := by
  dsimp only
  let Pf := pullback.map G₁.hom G₁.hom G₂.hom G₂.hom f f (𝟙 _)
    (by simpa using! hf.symm) (by simpa using! hf.symm)
  have hF := atPrimeNativeGroupMorphism_over R q x y G₁ G₂ f hf
  let PF := pullback.map (E₁).hom (E₁).hom (E₂).hom (E₂).hom F F (𝟙 _)
    (by simpa using! hF.symm) (by simpa using! hF.symm)
  apply nativeSourceAffinization_hom_ext
    (D := pullback G₁.hom G₁.hom) (X := pullback (E₁).hom (E₁).hom)
    (Y := Spec Γ(G₂.carrier,⊤)) (f := (E₁).mul ≫ F) (g := PF ≫ (E₂).mul)
    (atPrimeNativeProductAffinization R q x y G₁.hom hx hy hm)
    (atPrimeNativeProductToGlobal R q x y G₁.hom)
    (atPrimeNativeProductAffinization_restriction R q x y G₁.hom hx hy hm)
  calc
    atPrimeNativeProductToGlobal R q x y G₁.hom ≫ (E₁).mul ≫ F =
        G₁.mul ≫ G₁.carrier.toSpecΓ ≫ F := by
      rw [← Category.assoc, atPrimeNativeGroupExtension_mul_restriction, Category.assoc]
    _ = Pf ≫ G₂.mul ≫ G₂.carrier.toSpecΓ := by
      rw [nativeGlobalSpecMorphism_restriction, ← Category.assoc, hMul, Category.assoc]
    _ = Pf ≫ atPrimeNativeProductToGlobal R q x y G₂.hom ≫ (E₂).mul := by
      rw [atPrimeNativeGroupExtension_mul_restriction]
    _ = atPrimeNativeProductToGlobal R q x y G₁.hom ≫ PF ≫ (E₂).mul := by
      rw [← Category.assoc, ← atPrimeNativeGroupMorphism_pair_naturality R q x y G₁ G₂ f hf,
        Category.assoc]
      rfl
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupMorphism_one
#print axioms VasiuICM.atPrimeNativeGroupMorphism_inv
#print axioms VasiuICM.atPrimeNativeGroupMorphism_mul

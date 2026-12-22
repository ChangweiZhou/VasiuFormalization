import RequestProject.Reuse.AtPrimeNativeGroupExtensionGeometry
import RequestProject.Reuse.NativeGlobalSpecMorphismFunctorial
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable (G₁ G₂ : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable (f : G₁.carrier ⟶ G₂.carrier) (hf : f ≫ G₂.hom = G₁.hom)
set_option quotPrecheck false in
local notation "j" => (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι
local notation "s₁" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G₁.hom ≫ j)
local notation "s₂" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (G₂.hom ≫ j)
local notation "F" => nativeGlobalSpecMorphism f

include hf in
theorem atPrimeNativeGroupMorphism_over : F ≫ s₂ = s₁ :=
  nativeGlobalSpecMorphism_over _ (G₁.hom ≫ j) (G₂.hom ≫ j) f
    (by rw [← Category.assoc, hf])

theorem atPrimeNativeGroupMorphism_pair_naturality :
    let hF := atPrimeNativeGroupMorphism_over R q x y G₁ G₂ f hf
    atPrimeNativeProductToGlobal R q x y G₁.hom ≫
      pullback.map s₁ s₁ s₂ s₂ F F (𝟙 _)
        (by simpa using! hF.symm) (by simpa using! hF.symm) =
      pullback.map G₁.hom G₁.hom G₂.hom G₂.hom f f (𝟙 _)
        (by simpa using! hf.symm) (by simpa using! hf.symm) ≫
        atPrimeNativeProductToGlobal R q x y G₂.hom := by
  dsimp only
  apply pullback.hom_ext
  · simp only [atPrimeNativeProductToGlobal, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc,
      nativeGlobalSpecMorphism_restriction]
  · simp only [atPrimeNativeProductToGlobal, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc,
      nativeGlobalSpecMorphism_restriction]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupMorphism_over
#print axioms VasiuICM.atPrimeNativeGroupMorphism_pair_naturality

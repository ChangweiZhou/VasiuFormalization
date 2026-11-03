import RequestProject.Reuse.AtPrimeNativeGlobalSpecComparison
import RequestProject.Reuse.NativeGlobalSpecMorphismFunctorial
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D₁ D₂ : Scheme}
variable (g₁ : D₁ ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable (g₂ : D₂ ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g₂]
set_option quotPrecheck false in
local notation "j" => (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι
local notation "s₁" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g₁ ≫ j)
local notation "s₂" => nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q)) (g₂ ≫ j)
variable (F : Spec Γ(D₁,⊤) ⟶ Spec Γ(D₂,⊤))
variable (hF : F ≫ nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q))
    (g₂ ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι) =
  nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime q))
    (g₁ ≫ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι))

include hF in
/-- Reverse restriction is the actual lift in the proved Cartesian square. -/
def atPrimeNativeMorphismRestriction : D₁ ⟶ D₂ :=
  (atPrimeNativeGlobalSpec_isPullback R q x y g₂).lift (D₁.toSpecΓ ≫ F) g₁
    (by rw [Category.assoc, hF, nativeGlobalToSpec_over])

theorem atPrimeNativeMorphismRestriction_toSpec :
    atPrimeNativeMorphismRestriction R q x y g₁ g₂ F hF ≫ D₂.toSpecΓ = D₁.toSpecΓ ≫ F :=
  (atPrimeNativeGlobalSpec_isPullback R q x y g₂).lift_fst _ _ _

theorem atPrimeNativeMorphismRestriction_over :
    atPrimeNativeMorphismRestriction R q x y g₁ g₂ F hF ≫ g₂ = g₁ :=
  (atPrimeNativeGlobalSpec_isPullback R q x y g₂).lift_snd _ _ _

theorem nativeGlobalSpecMorphism_atPrimeRestriction :
    nativeGlobalSpecMorphism (atPrimeNativeMorphismRestriction R q x y g₁ g₂ F hF) = F :=
  (nativeGlobalSpecMorphism_unique _ F
    (atPrimeNativeMorphismRestriction_toSpec R q x y g₁ g₂ F hF).symm).symm

theorem atPrimeNativeMorphismRestriction_nativeGlobal
    (f : D₁ ⟶ D₂) (hf : f ≫ g₂ = g₁) :
    atPrimeNativeMorphismRestriction R q x y g₁ g₂ (nativeGlobalSpecMorphism f)
      (nativeGlobalSpecMorphism_over _ (g₁ ≫ j) (g₂ ≫ j) f
        (by rw [← Category.assoc, hf])) = f := by
  apply (atPrimeNativeGlobalSpec_isPullback R q x y g₂).hom_ext
  · rw [atPrimeNativeMorphismRestriction_toSpec, nativeGlobalSpecMorphism_restriction]
  · rw [atPrimeNativeMorphismRestriction_over, hf]
/-- Concrete bijection on the actual over-base morphisms; both maps are canonical. -/
def atPrimeNativeOverHomEquiv :
    {f : D₁ ⟶ D₂ // f ≫ g₂ = g₁} ≃
      {F : Spec Γ(D₁,⊤) ⟶ Spec Γ(D₂,⊤) // F ≫ s₂ = s₁} where
  toFun f := ⟨nativeGlobalSpecMorphism f.val,
    nativeGlobalSpecMorphism_over _ (g₁ ≫ j) (g₂ ≫ j) f.val
      (by rw [← Category.assoc, f.property])⟩
  invFun F := ⟨atPrimeNativeMorphismRestriction R q x y g₁ g₂ F.val F.property,
    atPrimeNativeMorphismRestriction_over R q x y g₁ g₂ F.val F.property⟩
  left_inv f := Subtype.ext (atPrimeNativeMorphismRestriction_nativeGlobal R q x y g₁ g₂ f.val f.property)
  right_inv F := Subtype.ext (nativeGlobalSpecMorphism_atPrimeRestriction R q x y g₁ g₂ F.val F.property)

end VasiuICM
#print axioms VasiuICM.atPrimeNativeMorphismRestriction
#print axioms VasiuICM.nativeGlobalSpecMorphism_atPrimeRestriction
#print axioms VasiuICM.atPrimeNativeMorphismRestriction_nativeGlobal

#print axioms VasiuICM.atPrimeNativeOverHomEquiv

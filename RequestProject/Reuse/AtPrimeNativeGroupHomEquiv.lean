import RequestProject.Reuse.AtPrimeNativeGroupMorphismReflection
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
local notation "E₁" => atPrimeNativeGroupExtension R q x y G₁ hx hy hm
local notation "E₂" => atPrimeNativeGroupExtension R q x y G₂ hx hy hm

/-- A concrete bijection of actual group-preserving over-base morphisms; no categorical framework or extension premise. -/
def atPrimeNativeGroupHomEquiv :
    {f : {f : G₁.carrier ⟶ G₂.carrier // f ≫ G₂.hom = G₁.hom} //
      G₁.one ≫ f.val = G₂.one ∧ G₁.inv ≫ f.val = f.val ≫ G₂.inv ∧
      G₁.mul ≫ f.val = pullback.map G₁.hom G₁.hom G₂.hom G₂.hom f.val f.val (𝟙 _)
        (by simpa using! f.property.symm) (by simpa using! f.property.symm) ≫ G₂.mul} ≃
    {F : {F : (E₁).carrier ⟶ (E₂).carrier // F ≫ (E₂).hom = (E₁).hom} //
      (E₁).one ≫ F.val = (E₂).one ∧ (E₁).inv ≫ F.val = F.val ≫ (E₂).inv ∧
      (E₁).mul ≫ F.val = pullback.map (E₁).hom (E₁).hom (E₂).hom (E₂).hom F.val F.val (𝟙 _)
        (by simpa using! F.property.symm) (by simpa using! F.property.symm) ≫ (E₂).mul} :=
  (atPrimeNativeOverHomEquiv R q x y G₁.hom G₂.hom).subtypeEquiv fun f =>
    and_congr (atPrimeNativeGroupMorphism_one_iff R q x y G₁ G₂ hx hy hm f.val f.property)
      (and_congr (atPrimeNativeGroupMorphism_inv_iff R q x y G₁ G₂ hx hy hm f.val f.property)
        (atPrimeNativeGroupMorphism_mul_iff R q x y G₁ G₂ hx hy hm f.val f.property))

theorem atPrimeNativeGroupHomEquiv_apply (f) :
    (atPrimeNativeGroupHomEquiv R q x y G₁ G₂ hx hy hm f).val.val =
      nativeGlobalSpecMorphism f.val.val := rfl

theorem atPrimeNativeGroupHomEquiv_symm_apply (F) :
    ((atPrimeNativeGroupHomEquiv R q x y G₁ G₂ hx hy hm).symm F).val.val =
      atPrimeNativeMorphismRestriction R q x y G₁.hom G₂.hom F.val.val F.val.property := rfl
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupHomEquiv
#print axioms VasiuICM.atPrimeNativeGroupHomEquiv_apply
#print axioms VasiuICM.atPrimeNativeGroupHomEquiv_symm_apply

import RequestProject.Reuse.AtPrimeNativeGroupMorphismOperations
import RequestProject.Reuse.AtPrimeNativeMorphismRestriction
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
local notation "E₁" => atPrimeNativeGroupExtension R q x y G₁ hx hy hm
local notation "E₂" => atPrimeNativeGroupExtension R q x y G₂ hx hy hm
local notation "F" => nativeGlobalSpecMorphism f

include hf in
theorem atPrimeNativeGroupMorphism_one_iff :
    G₁.one ≫ f = G₂.one ↔ (E₁).one ≫ F = (E₂).one := by
  constructor
  · exact atPrimeNativeGroupMorphism_one R q x y G₁ G₂ hx hy hm f
  · intro h
    apply (atPrimeNativeGlobalSpec_isPullback R q x y G₂.hom).hom_ext
    · calc
        (G₁.one ≫ f) ≫ G₂.carrier.toSpecΓ = G₁.one ≫ G₁.carrier.toSpecΓ ≫ F := by
          rw [Category.assoc, ← nativeGlobalSpecMorphism_restriction]
        _ = (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι ≫ (E₂).one := by
          rw [← Category.assoc, ← atPrimeNativeGroupExtension_one_restriction R q x y G₁ hx hy hm, Category.assoc, h]
        _ = G₂.one ≫ G₂.carrier.toSpecΓ := atPrimeNativeGroupExtension_one_restriction R q x y G₂ hx hy hm
    · rw [Category.assoc, hf, G₁.one_hom, G₂.one_hom]

include hf in
theorem atPrimeNativeGroupMorphism_inv_iff :
    G₁.inv ≫ f = f ≫ G₂.inv ↔ (E₁).inv ≫ F = F ≫ (E₂).inv := by
  constructor
  · exact atPrimeNativeGroupMorphism_inv R q x y G₁ G₂ hx hy hm f
  · intro h
    apply (atPrimeNativeGlobalSpec_isPullback R q x y G₂.hom).hom_ext
    · calc
        (G₁.inv ≫ f) ≫ G₂.carrier.toSpecΓ = G₁.inv ≫ G₁.carrier.toSpecΓ ≫ F := by
          rw [Category.assoc, ← nativeGlobalSpecMorphism_restriction]
        _ = G₁.carrier.toSpecΓ ≫ (E₁).inv ≫ F := by
          rw [← Category.assoc, ← atPrimeNativeGroupExtension_inv_restriction R q x y G₁ hx hy hm, Category.assoc]
        _ = G₁.carrier.toSpecΓ ≫ F ≫ (E₂).inv := by rw [h]
        _ = (f ≫ G₂.inv) ≫ G₂.carrier.toSpecΓ := by
          rw [← Category.assoc, nativeGlobalSpecMorphism_restriction, Category.assoc,
            atPrimeNativeGroupExtension_inv_restriction R q x y G₂ hx hy hm, ← Category.assoc]
    · simp only [Category.assoc, G₂.inv_hom, hf, G₁.inv_hom]

theorem atPrimeNativeGroupMorphism_mul_iff :
    let Pf := pullback.map G₁.hom G₁.hom G₂.hom G₂.hom f f (𝟙 _)
      (by simpa using! hf.symm) (by simpa using! hf.symm)
    let hF := atPrimeNativeGroupMorphism_over R q x y G₁ G₂ f hf
    let PF := pullback.map (E₁).hom (E₁).hom (E₂).hom (E₂).hom F F (𝟙 _)
      (by simpa using! hF.symm) (by simpa using! hF.symm)
    G₁.mul ≫ f = Pf ≫ G₂.mul ↔ (E₁).mul ≫ F = PF ≫ (E₂).mul := by
  dsimp only
  constructor
  · exact atPrimeNativeGroupMorphism_mul R q x y G₁ G₂ hx hy hm f hf
  · intro h
    let Pf := pullback.map G₁.hom G₁.hom G₂.hom G₂.hom f f (𝟙 _)
      (by simpa using! hf.symm) (by simpa using! hf.symm)
    have hF := atPrimeNativeGroupMorphism_over R q x y G₁ G₂ f hf
    let PF := pullback.map (E₁).hom (E₁).hom (E₂).hom (E₂).hom F F (𝟙 _)
      (by simpa using! hF.symm) (by simpa using! hF.symm)
    have hn : atPrimeNativeProductToGlobal R q x y G₁.hom ≫ PF =
        Pf ≫ atPrimeNativeProductToGlobal R q x y G₂.hom :=
      atPrimeNativeGroupMorphism_pair_naturality R q x y G₁ G₂ f hf
    change (E₁).mul ≫ F = PF ≫ (E₂).mul at h
    apply (atPrimeNativeGlobalSpec_isPullback R q x y G₂.hom).hom_ext
    · calc
        (G₁.mul ≫ f) ≫ G₂.carrier.toSpecΓ = G₁.mul ≫ G₁.carrier.toSpecΓ ≫ F := by
          rw [Category.assoc, ← nativeGlobalSpecMorphism_restriction]
        _ = atPrimeNativeProductToGlobal R q x y G₁.hom ≫ (E₁).mul ≫ F := by
          rw [← Category.assoc, ← atPrimeNativeGroupExtension_mul_restriction R q x y G₁ hx hy hm, Category.assoc]
        _ = atPrimeNativeProductToGlobal R q x y G₁.hom ≫ PF ≫ (E₂).mul :=
          congrArg (atPrimeNativeProductToGlobal R q x y G₁.hom ≫ ·) h
        _ = (atPrimeNativeProductToGlobal R q x y G₁.hom ≫ PF) ≫ (E₂).mul :=
          (Category.assoc _ _ _).symm
        _ = (Pf ≫ atPrimeNativeProductToGlobal R q x y G₂.hom) ≫ (E₂).mul :=
          congrArg (· ≫ (E₂).mul) hn
        _ = Pf ≫ atPrimeNativeProductToGlobal R q x y G₂.hom ≫ (E₂).mul :=
          Category.assoc _ _ _
        _ = Pf ≫ G₂.mul ≫ G₂.carrier.toSpecΓ :=
          congrArg (Pf ≫ ·) (atPrimeNativeGroupExtension_mul_restriction R q x y G₂ hx hy hm)
        _ = (Pf ≫ G₂.mul) ≫ G₂.carrier.toSpecΓ := (Category.assoc _ _ _).symm

    · simp only [Category.assoc, hf, G₁.mul_hom, G₂.mul_hom,
        pullback.map, pullback.lift_fst_assoc]
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGroupMorphism_one_iff
#print axioms VasiuICM.atPrimeNativeGroupMorphism_inv_iff
#print axioms VasiuICM.atPrimeNativeGroupMorphism_mul_iff

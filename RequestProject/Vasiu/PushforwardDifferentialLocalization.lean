import RequestProject.Vasiu.OriginalDifferentialLocalization
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Actual pushforward differential localization from actual affine preimage.
Transport helpers adapted from exact ea7784c baseline:
ModuleSectionBasicOpenLocalization blob 7c86626a77dcde06c6cf6af245a4610d0be7ef42;
ModulePushforwardBasicOpenClearing blob 4deee36ad1b65ff61124d686129a38223399a8e0.
Unused frame imports removed. Final theorem derives both clearing properties
from checked original differential localization; no localization premise remains. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM
section GenericClearing
variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (f : Γ(X, U))
local instance basicOpenSectionModule : Module Γ(X, U) Γ(M, X.basicOpen f) :=
  Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom

/-- Construct localization from actual numerator extension and actual power torsion. -/
theorem moduleBasicRestriction_isLocalizedModule_of_clearing
    (hnum : ∀ x : Γ(M, X.basicOpen f), ∃ (n : ℕ) (y : Γ(M, U)),
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • x)
    (hker : ∀ x : Γ(M, U),
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op x = 0 → ∃ n : ℕ, f ^ n • x = 0) :
    IsLocalizedModule (Submonoid.powers f) (originalModuleBasicRestriction M f) := by
  constructor
  · rintro ⟨_, n, rfl⟩
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : Γ(M, X.basicOpen f) =>
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • x)
    rw [map_pow]
    have hunit : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n) :=
      IsUnit.pow n (RingedSpace.isUnit_res_basicOpen _ f)
    exact hunit.smul_bijective
  · intro x
    obtain ⟨n, y, hy⟩ := hnum x
    refine ⟨⟨y, ⟨f ^ n, n, rfl⟩⟩, ?_⟩
    change X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n) • x =
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op y
    rw [map_pow]
    exact hy.symm
  · intro x y hxy
    have hz : M.presheaf.map (homOfLE (X.basicOpen_le f)).op (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨n, hn⟩ := hker (x - y) hz
    refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
    change f ^ n • x = f ^ n • y
    rw [← sub_eq_zero, ← smul_sub]
    exact hn


end GenericClearing

section PushforwardClearing
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
  (V : Y.Opens) (b : Γ(Y, V))
private theorem pushforward_basicOpen_numerator
    (hnum : ∀ x : Γ(M, X.basicOpen (f.app V b)), ∃ (n : ℕ) (y : Γ(M, f ⁻¹ᵁ V)),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op (f.app V b)) ^ n • x)
    (x : Γ((pushforward f).obj M, Y.basicOpen b)) :
    ∃ (n : ℕ) (y : Γ((pushforward f).obj M, V)),
      ((pushforward f).obj M).presheaf.map (homOfLE (Y.basicOpen_le b)).op y =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ n • x := by
  let i := homOfLE (Y.basicOpen_le b)
  let j : X.basicOpen (f.app V b) ⟶ f ⁻¹ᵁ Y.basicOpen b :=
    eqToHom (Scheme.preimage_basicOpen f b).symm
  have hres (y : Γ(M, f ⁻¹ᵁ V)) :
      M.presheaf.map j.op (M.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op y) =
        M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op y := by
    rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 2
  have hcoeff : X.presheaf.map j.op
      (f.app (Y.basicOpen b) (Y.presheaf.map i.op b)) =
        X.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op (f.app V b) := by
    have h := ConcreteCategory.congr_hom (f.naturality i.op) b
    change f.app (Y.basicOpen b) (Y.presheaf.map i.op b) =
      X.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op (f.app V b) at h
    rw [h, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
    congr 2
  obtain ⟨n, y, hy⟩ := hnum (M.presheaf.map j.op x)
  refine ⟨n, y, ?_⟩
  change M.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op y =
    HSMul.hSMul (α := Γ(X, f ⁻¹ᵁ Y.basicOpen b))
      (β := Γ(M, f ⁻¹ᵁ Y.basicOpen b))
      (f.app (Y.basicOpen b) ((Y.presheaf.map i.op b) ^ n)) x
  rw [map_pow]
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
  rw [hres, M.map_smul, map_pow, hcoeff]
  exact hy

private theorem pushforward_basicOpen_power_kernel
    (hker : ∀ x : Γ(M, f ⁻¹ᵁ V),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op x = 0 →
        ∃ n : ℕ, (f.app V b) ^ n • x = 0)
    (x : Γ((pushforward f).obj M, V))
    (hx : ((pushforward f).obj M).presheaf.map (homOfLE (Y.basicOpen_le b)).op x = 0) :
    ∃ n : ℕ, b ^ n • x = 0 := by
  let j : X.basicOpen (f.app V b) ⟶ f ⁻¹ᵁ Y.basicOpen b :=
    eqToHom (Scheme.preimage_basicOpen f b).symm
  have hz := congrArg (M.presheaf.map j.op) hx
  change M.presheaf.map j.op
    (M.presheaf.map ((TopologicalSpace.Opens.map f.base).map
      (homOfLE (Y.basicOpen_le b))).op x) = M.presheaf.map j.op 0 at hz
  rw [map_zero, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp] at hz
  have he : ((TopologicalSpace.Opens.map f.base).map
      (homOfLE (Y.basicOpen_le b))).op ≫ j.op =
      (homOfLE (X.basicOpen_le (f.app V b))).op := Subsingleton.elim _ _
  rw [he] at hz
  obtain ⟨n, hn⟩ := hker x hz
  refine ⟨n, ?_⟩
  change HSMul.hSMul (α := Γ(X, f ⁻¹ᵁ V)) (β := Γ(M, f ⁻¹ᵁ V))
    (f.app V (b ^ n)) x = 0
  rw [map_pow]
  exact hn

/-- Localization of the original pushforward restriction follows from the
actual two denominator-clearing assertions on its whole preimage. -/
theorem pushforward_basicOpenRestriction_isLocalizedModule
    (hnum : ∀ x : Γ(M, X.basicOpen (f.app V b)), ∃ (n : ℕ) (y : Γ(M, f ⁻¹ᵁ V)),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op (f.app V b)) ^ n • x)
    (hker : ∀ x : Γ(M, f ⁻¹ᵁ V),
      M.presheaf.map (homOfLE (X.basicOpen_le (f.app V b))).op x = 0 →
        ∃ n : ℕ, (f.app V b) ^ n • x = 0) :
    letI : Module Γ(Y, V) Γ((pushforward f).obj M, Y.basicOpen b) :=
      Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
    IsLocalizedModule (Submonoid.powers b)
      (originalModuleBasicRestriction ((pushforward f).obj M) b) := by
  exact moduleBasicRestriction_isLocalizedModule_of_clearing ((pushforward f).obj M) b
    (pushforward_basicOpen_numerator f M V b hnum)
    (pushforward_basicOpen_power_kernel f M V b hker)


end PushforwardClearing

theorem pushforward_originalDifferentialBasicRestriction_isLocalizedModule
    {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ Y) [IsAffineHom g]
    (V : Y.Opens) (hV : IsAffineOpen V) (b : Γ(Y, V)) :
    letI : Module Γ(Y, V) Γ((pushforward g).obj sX.kaehler, Y.basicOpen b) :=
      Module.compHom _ (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op).hom
    IsLocalizedModule (Submonoid.powers b)
      (originalModuleBasicRestriction ((pushforward g).obj sX.kaehler) b) := by
  let W := g ⁻¹ᵁ V
  let c := g.app V b
  letI : Module Γ(X, W) Γ(sX.kaehler, X.basicOpen c) :=
    Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le c)).op).hom
  letI : IsLocalizedModule (Submonoid.powers c)
      (originalModuleBasicRestriction sX.kaehler c) :=
    originalDifferentialBasicRestriction_isLocalizedModule sX W (hV.preimage g) c
  apply pushforward_basicOpenRestriction_isLocalizedModule g sX.kaehler V b
  · intro x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj
      (Submonoid.powers c) (originalModuleBasicRestriction sX.kaehler c) x
    refine ⟨n, y, ?_⟩
    change X.presheaf.map (homOfLE (X.basicOpen_le c)).op (c ^ n) • x =
      sX.kaehler.presheaf.map (homOfLE (X.basicOpen_le c)).op y at hy
    simpa only [map_pow] using! hy.symm
  · intro x hx
    have hz : originalModuleBasicRestriction sX.kaehler c x =
        originalModuleBasicRestriction sX.kaehler c 0 := by
      simpa only [map_zero] using! hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers c) (f := originalModuleBasicRestriction sX.kaehler c) hz
    exact ⟨n, by simpa using! hn⟩

end VasiuICM
#print axioms VasiuICM.pushforward_originalDifferentialBasicRestriction_isLocalizedModule


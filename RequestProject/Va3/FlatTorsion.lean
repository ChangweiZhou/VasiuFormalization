import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import RequestProject.Conditional.HealthyRegularScheme
import RequestProject.Foundations.IntegralBirationalIso

/-!
# Sections of a flat scheme have no torsion

For `g : X ⟶ S` flat with `S` affine and `π ∈ Γ(S, ⊤)` regular, the image of `π` is a non-zero-divisor
on the sections over every affine open of `X`. Gives (T) and the torsion half of (N) on the route
to `IsGood` from flatness over the base.
-/

noncomputable section

namespace VasiuICM.FlatTorsion

open AlgebraicGeometry CategoryTheory

universe u

theorem eq_zero_of_pow_mul {X S : Scheme.{u}} (g : X ⟶ S) [Flat g] [IsAffine S] (π : Γ(S, ⊤))
    (hπ : IsRegular π) (V : X.Opens) (hV : IsAffineOpen V) (n : ℕ) (b : Γ(X, V))
    (h : g.appLE ⊤ V le_top π ^ n * b = 0) : b = 0 := by
  letI := (g.appLE ⊤ V le_top).hom.toAlgebra
  haveI : Module.Flat Γ(S, ⊤) Γ(X, V) :=
    HasRingHomProperty.appLE @Flat g inferInstance ⟨⊤, isAffineOpen_top S⟩ ⟨V, hV⟩ le_top
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := Γ(X, V)) (hπ.pow n)
  apply hreg
  change π ^ n • b = π ^ n • 0
  rw [smul_zero, Algebra.smul_def, map_pow]
  exact h

/-- **Sections of a normal scheme over an affine open are integrally closed in the localization at
a non-zero-divisor.** -/
theorem closed_away_of_isNormalScheme {X : Scheme.{u}} (hX : VasiuICM.ICMGeometry.IsNormalScheme X)
    (W : X.Opens) (hW : IsAffineOpen W) (s : Γ(X, W))
    (hs : ∀ (n : ℕ) (a : Γ(X, W)), s ^ n * a = 0 → a = 0) :
    ∀ x : Localization.Away s, IsIntegral Γ(X, W) x → ∃ a : Γ(X, W), algebraMap Γ(X, W) _ a = x := by
  refine VasiuICM.IntegralBirational.closed_away_of_localizations s hs (fun m hm => ?_)
  let y : PrimeSpectrum Γ(X, W) := ⟨m, hm.isPrime⟩
  have hy : hW.fromSpec y ∈ W := by
    have h := Set.mem_range_self (f := hW.fromSpec) y
    rw [hW.range_fromSpec] at h; exact h
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hW.fromSpec y, hy⟩
  haveI : IsLocalization m.primeCompl (X.presheaf.stalk (hW.fromSpec y)) :=
    hW.isLocalization_stalk' y hy
  let e : Localization.AtPrime m ≃ₐ[Γ(X, W)] X.presheaf.stalk (hW.fromSpec y) :=
    IsLocalization.algEquiv m.primeCompl _ _
  obtain ⟨hd, hic⟩ := hX (hW.fromSpec y)
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- Open subschemes of normal schemes are normal. -/
theorem isNormalScheme_opens {X : Scheme.{u}} (hX : VasiuICM.ICMGeometry.IsNormalScheme X)
    (O : X.Opens) : VasiuICM.ICMGeometry.IsNormalScheme (O : Scheme) := by
  intro y
  let e : X.presheaf.stalk (O.ι y) ≃+* (O : Scheme).presheaf.stalk y :=
    (asIso (O.ι.stalkMap y)).commRingCatIsoToRingEquiv
  obtain ⟨hd, hic⟩ := hX (O.ι y)
  exact ⟨e.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e⟩

/-- Normal schemes are reduced. -/
theorem isReduced_of_isNormalScheme {X : Scheme.{u}} (hX : VasiuICM.ICMGeometry.IsNormalScheme X) :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (hX x).1
    infer_instance
  exact isReduced_of_isReduced_stalk X

/-- **`π`-normality of a scheme over an affine base** on its affine opens: no `π`-torsion, and
integrally closed in the localization at `π`. This is what normality and flatness over a DVR are
used for. -/
def PiNormal {X S : Scheme.{u}} (g : X ⟶ S) (π : Γ(S, ⊤)) : Prop :=
  ∀ W : X.Opens, IsAffineOpen W →
    (∀ (n : ℕ) (a : Γ(X, W)), g.appLE ⊤ W le_top π ^ n * a = 0 → a = 0) ∧
    ∀ x : Localization.Away (g.appLE ⊤ W le_top π), IsIntegral Γ(X, W) x →
      ∃ a : Γ(X, W), algebraMap Γ(X, W) _ a = x

/-- Normal and flat gives `π`-normal. -/
theorem piNormal_of_normal_flat {X S : Scheme.{u}} (g : X ⟶ S) [Flat g] [IsAffine S]
    (π : Γ(S, ⊤)) (hπ : IsRegular π) (hX : VasiuICM.ICMGeometry.IsNormalScheme X) :
    PiNormal g π := fun W hW =>
  have htors := fun n a h => eq_zero_of_pow_mul g π hπ W hW n a h
  ⟨htors, closed_away_of_isNormalScheme hX W hW _ htors⟩

/-- `π`-normality passes to open subschemes. -/
theorem PiNormal.comp_openImmersion {X Y S : Scheme.{u}} {g : X ⟶ S} {π : Γ(S, ⊤)}
    (h : PiNormal g π) (j : Y ⟶ X) [IsOpenImmersion j] : PiNormal (j ≫ g) π := by
  intro W hW
  have hW' : IsAffineOpen (j ''ᵁ W) := hW.image_of_isOpenImmersion j
  obtain ⟨htors, hcl⟩ := h _ hW'
  let e : Γ(X, j ''ᵁ W) ≃+* Γ(Y, W) := (j.appIso W).commRingCatIsoToRingEquiv
  have he : ∀ a, e a = j.appLE (j ''ᵁ W) W (j.preimage_image_eq W).ge a := fun a => by
    change (j.appIso W).hom a = _
    rw [Scheme.Hom.appIso_hom']
  have hs : (j ≫ g).appLE ⊤ W le_top π = e (g.appLE ⊤ (j ''ᵁ W) le_top π) := by
    rw [he, ← CommRingCat.comp_apply]
    exact congrArg (fun φ : Γ(S, ⊤) ⟶ Γ(Y, W) => φ π)
      (Scheme.Hom.appLE_comp_appLE j g ⊤ (j ''ᵁ W) W le_top (j.preimage_image_eq W).ge).symm
  rw [hs]
  refine ⟨fun n a ha => ?_, ?_⟩
  · have : e (g.appLE ⊤ (j ''ᵁ W) le_top π ^ n * e.symm a) = 0 := by
      rw [map_mul, map_pow, e.apply_symm_apply, ha]
    have := htors n _ ((map_eq_zero_iff e e.injective).1 this)
    simpa using congrArg e this
  · have h2 : ∀ x : Localization.Away (e.symm (e (g.appLE ⊤ (j ''ᵁ W) le_top π))),
        IsIntegral Γ(X, j ''ᵁ W) x → ∃ a, algebraMap Γ(X, j ''ᵁ W) _ a = x := by
      rw [e.symm_apply_apply]; exact hcl
    exact VasiuICM.IntegralBirational.closed_of_ringEquiv e.symm _ h2 _

end VasiuICM.FlatTorsion

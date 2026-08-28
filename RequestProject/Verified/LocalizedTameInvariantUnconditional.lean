import RequestProject.Conditional.LocalizedTameInvariant

/-!
# Localization of an invariant algebra is a theorem

`RequestProject/Conditional/LocalizedTameInvariant.lean` isolated, as the named hypothesis
`VasiuICM.Conditional.LocalizationTameInvariantPackage`, the standard statement that
localization commutes with taking invariants of a finite group action:

> if `A = B^G` for a finite group `G` acting on `B` by `A`-algebra automorphisms, and
> `s ∈ A`, then `A_s = (B_{f(s)})^G` for the induced action on the localization.

This file proves it, in the exact form the project uses (principal localizations, the
project's `localizedAdjacentAction`), with no domain, flatness or non-zero-divisor
hypothesis:

* `VasiuICM.Verified.isInvariant_localizedAdjacentAction` — the theorem;
* `VasiuICM.Verified.localizationTameInvariantPackage` — the project's package,
  discharged;
* `VasiuICM.Verified.localization_fixedSubalgebra_equiv_unconditional` — the project's
  consumer `VasiuICM.Conditional.localization_fixedSubalgebra_equiv` without its package
  argument.

The proof is the classical denominator-clearing argument: a fixed element of the
localization is `b / f(s)^n`; for each `g` the equality `g·b / f(s)^n = b / f(s)^n` gives
an exponent `k g` with `f(s)^{k g} (g·b) = f(s)^{k g} b`; since `G` is finite one exponent
`K` works for all `g`, so `f(s)^K b` is genuinely `G`-fixed, hence comes from `A`, and
dividing back by `f(s)^{n+K}` exhibits the original element as coming from `A_s`.

This is the localized invariance input used in the descent steps of §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient` and Proposition
`prop:downward-descent`), where a finite group action is localized before the quotient is
formed.
-/

universe u v w

namespace VasiuICM
namespace Verified

open VasiuICM.Conditional

/-- **Localization commutes with invariants of a finite group action.**

For a finite group `G` acting on a commutative ring `B` by `A`-algebra automorphisms with
`A = B^G` (Mathlib's `Algebra.IsInvariant`), and any `s : A`, the induced action on the
principal localization `B_{f(s)}` again has invariant subring the principal localization
`A_s`.

This is the content of the previously assumed
`VasiuICM.Conditional.LocalizationTameInvariantPackage`, used in the localized descent
steps of §7 of `Vasiu_integral_models_streamlined.tex`. -/
theorem isInvariant_localizedAdjacentAction
    {A : Type u} {B : Type v} {G : Type w}
    [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
    (rho : G →* (B ≃ₐ[A] B)) (s : A)
    (hInv : letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
      Algebra.IsInvariant A B G) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
    letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
    letI : Algebra (Localization.Away s)
        (Localization.Away (algebraMap A B s)) :=
      (Localization.awayMap (algebraMap A B) s).toAlgebra
    letI : MulSemiringAction G (Localization.Away (algebraMap A B s)) :=
      MulSemiringAction.compHom _ (localizedAdjacentAction rho s)
    Algebra.IsInvariant (Localization.Away s)
      (Localization.Away (algebraMap A B s)) G := by
  letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
  letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
  letI : Algebra (Localization.Away s) (Localization.Away (algebraMap A B s)) :=
    (Localization.awayMap (algebraMap A B) s).toAlgebra
  letI : MulSemiringAction G (Localization.Away (algebraMap A B s)) :=
    MulSemiringAction.compHom _ (localizedAdjacentAction rho s)
  constructor
  intro y hy
  obtain ⟨⟨b, tt⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap A B s)) y
  obtain ⟨n, hn⟩ := tt.2
  have hn' : (algebraMap A B s) ^ n = (tt : B) := hn
  have htt : ∀ g : G, (rho g (tt : B)) = (tt : B) := by
    intro g; rw [← hn', map_pow, (rho g).commutes]
  have hgy : ∀ g : G,
      IsLocalization.mk' (Localization.Away (algebraMap A B s)) (rho g b) tt
        = IsLocalization.mk' (Localization.Away (algebraMap A B s)) b tt := by
    intro g
    have h := hy g
    rw [show (g • IsLocalization.mk' (Localization.Away (algebraMap A B s)) b tt)
        = localizedAdjacentAction rho s g
          (IsLocalization.mk' (Localization.Away (algebraMap A B s)) b tt) from rfl,
      localizedAdjacentAction_mk] at h
    convert h using 2
    exact (Subtype.ext (htt g)).symm
  have hex : ∀ g : G, ∃ k : ℕ,
      (algebraMap A B s) ^ k * rho g b = (algebraMap A B s) ^ k * b := by
    intro g
    obtain ⟨c, hc⟩ := (Submonoid.LocalizationMap.mk'_eq_of_same
      (IsLocalization.toLocalizationMap (Submonoid.powers (algebraMap A B s))
        (Localization.Away (algebraMap A B s)))).mp (hgy g)
    obtain ⟨k, hk⟩ := c.2
    have hk' : (algebraMap A B s) ^ k = (c : B) := hk
    exact ⟨k, by rw [hk']; exact hc⟩
  choose k hk using hex
  classical
  set K := ∑ g : G, k g with hKdef
  have hKle : ∀ g : G, k g ≤ K := fun g =>
    Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  have hbig : ∀ g : G, (algebraMap A B s) ^ K * rho g b = (algebraMap A B s) ^ K * b := by
    intro g
    have hle := hKle g
    have hsplit : (algebraMap A B s) ^ K
        = (algebraMap A B s) ^ (K - k g) * (algebraMap A B s) ^ (k g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, mul_assoc, mul_assoc, hk g]
  have hinvb : ∀ g : G,
      g • ((algebraMap A B s) ^ K * b) = (algebraMap A B s) ^ K * b := by
    intro g
    show rho g ((algebraMap A B s) ^ K * b) = _
    rw [map_mul, map_pow, (rho g).commutes, hbig g]
  obtain ⟨a, ha⟩ := hInv.isInvariant _ hinvb
  refine ⟨IsLocalization.mk' (Localization.Away s) a
    (⟨s ^ (n + K), ⟨n + K, rfl⟩⟩ : Submonoid.powers s), ?_⟩
  show Localization.awayMap (algebraMap A B) s _ = _
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_iff_eq]
  simp only [map_pow]
  rw [ha, ← hn']
  ring_nf

/-- **The project's localization/invariants package, discharged.**

`VasiuICM.Conditional.LocalizationTameInvariantPackage` is a theorem, not a hypothesis. -/
theorem localizationTameInvariantPackage :
    LocalizationTameInvariantPackage.{u, v, w} where
  localized_isInvariant := by
    intro A B G _ _ _ _ _ rho s hInv
    exact isInvariant_localizedAdjacentAction rho s hInv

/-- **The localized fixed-algebra identity, with the package discharged.**

`VasiuICM.Conditional.localization_fixedSubalgebra_equiv` without its package
argument. -/
theorem localization_fixedSubalgebra_equiv_unconditional
    {A : Type u} {B : Type v} {G : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Fintype G]
    (rho : G →* (B ≃ₐ[A] B))
    (hInv : letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
      Algebra.IsInvariant A B G)
    (s : A) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
    letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
    letI : Algebra (Localization.Away s)
        (Localization.Away (algebraMap A B s)) :=
      (Localization.awayMap (algebraMap A B) s).toAlgebra
    letI : MulSemiringAction G (Localization.Away (algebraMap A B s)) :=
      MulSemiringAction.compHom _ (localizedAdjacentAction rho s)
    Algebra.IsInvariant (Localization.Away s)
      (Localization.Away (algebraMap A B s)) G :=
  localization_fixedSubalgebra_equiv localizationTameInvariantPackage rho hInv s

end Verified
end VasiuICM

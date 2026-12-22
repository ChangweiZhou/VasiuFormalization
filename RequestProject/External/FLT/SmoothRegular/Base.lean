/-
Backport of the regular-local-ring definitions of `Mathlib.RingTheory.RegularLocalRing.Defs`
(Copyright (c) 2025 Nailin Guan, Apache-2.0), as they appear in the Mathlib revision pinned by
Anthropic's `fermats-last-theorem` at commit `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`
(`leanprover-community/mathlib4` at `db584cd6d46c92f209a44c0f1c829460d327499d`).
The pinned Mathlib of this project (v4.28.0, `8f9d9cff6bd728b17a24e163c9402775d9e6a365`) does not
contain them, and the FLT closure ported in this directory is stated in terms of them.

Provenance: the two class declarations and the statements of the API lemmas are copied from the
upstream file; the proofs of `IsRegularLocalRing.of_ringEquiv`, `IsRegularRing.of_ringEquiv` and
of the Nakayama identity `spanFinrank_maximalIdeal_eq_finrank_cotangentSpace` are re-proved here,
because the Mathlib lemmas they use upstream (`map_ringEquiv_maximalIdeal`,
`Ideal.spanFinrank_map_eq_of_ringEquiv`, `spanFinrank_maximalIdeal_eq_finrank_cotangentSpace`,
`RingEquiv.map_primeCompl_comap_eq`) do not exist in the pinned Mathlib.  The Nakayama identity is
obtained from this project's own `VasiuICM.Foundations` development.
-/
import Mathlib
import RequestProject.Foundations.RegularLocalRing

/-!
# Regular local rings and regular rings (backport)

This file provides the two classes `IsRegularLocalRing` and `IsRegularRing` with exactly the
definitions of the Mathlib revision used by the FLT project, together with the small API that the
ported FLT closure uses, and the bridge to this project's own regularity predicate
`VasiuICM.Foundations.IsRegularLocalRing` (Krull dimension equals embedding dimension), whose
consequence "a regular local ring is a domain" is what Va3 6.2.3's field `N` consumes.
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open IsLocalRing

universe u

/-- Compatibility alias for the newer-Mathlib name used by the ported FLT closure: the powers of
an element are disjoint from a prime ideal exactly when the element avoids it. -/
theorem Ideal.disjoint_powers_iff_notMem_of_isPrime {A : Type*} [CommSemiring A] (y : A)
    {I : Ideal A} [I.IsPrime] :
    Disjoint (Submonoid.powers y : Set A) (I : Set A) ↔ y ∉ I :=
  Ideal.disjoint_powers_iff_notMem y (Ideal.IsPrime.isRadical ‹I.IsPrime›)

-- `IsRegularLocalRing` and `isRegularLocalRing_iff` were a backport of Mathlib's definitions;
-- since Mathlib v4.31.0 they come from `Mathlib.RingTheory.RegularLocalRing.Defs` (identical statements).

variable (R : Type*) [CommRing R]

/-- A finitely generated submodule is spanned by a finset of cardinality its `spanFinrank`.
(The pinned Mathlib only has the `Set`-valued version.) -/
theorem Submodule.FG.exists_span_finset_card_eq_spanFinrank {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {J : Submodule A M} (hJ : Submodule.FG J) :
    ∃ s : Finset M, s.card = J.spanFinrank ∧ Submodule.span A (s : Set M) = J := by
  classical
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hJ
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hs
  refine ⟨hfin.toFinset, ?_, by simpa using! hspan⟩
  have h := hs
  rw [Set.Finite.encard_eq_coe_toFinset_card hfin] at h
  exact_mod_cast h

/-- The minimal number of generators does not increase under a ring map — the universe-polymorphic
form of the pinned Mathlib's `Ideal.spanFinrank_map_le_of_fg`. -/
theorem Ideal.spanFinrank_map_le_of_fg' {A : Type*} [CommRing A] {B : Type*} [CommRing B]
    (f : A →+* B) (I : Ideal A) (hI : I.FG) : (I.map f).spanFinrank ≤ I.spanFinrank := by
  classical
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hI
  rw [Ideal.submodule_span_eq] at hspan
  have hmap : I.map f = Ideal.span ((f : A → B) '' (s : Set A)) := by
    rw [← hspan, Ideal.map_span]
  rw [hmap, ← hcard]
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite
    ((s : Set A).toFinite.image _)) ?_
  exact le_trans (Set.ncard_image_le (s : Set A).toFinite) (le_of_eq (Set.ncard_coe_finset s))

/-- Krull's height theorem for the maximal ideal of a Noetherian local ring. -/
lemma ringKrullDim_le_spanFinrank_maximalIdeal [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim R ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
  have h := Ideal.height_le_spanFinrank (maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h

/-- **Nakayama's dictionary**: the minimal number of generators of the maximal ideal of a
Noetherian local ring is the dimension of its cotangent space. -/
theorem IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace
    [IsLocalRing R] [IsNoetherianRing R] :
    (maximalIdeal R).spanFinrank =
      Module.finrank (ResidueField R) (CotangentSpace R) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨t, hcard, hspan⟩ := VasiuICM.Foundations.exists_span_eq_maximalIdeal (R := R)
    refine le_trans ?_ hcard
    rw [← hspan]
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (t : Set R).toFinite) ?_
    exact le_of_eq (Set.ncard_coe_finset t)
  · obtain ⟨s, hs, hspan⟩ :=
      Submodule.FG.exists_span_set_encard_eq_spanFinrank ((maximalIdeal R).fg_of_isNoetherianRing)
    have hfin : s.Finite := Set.finite_of_encard_eq_coe hs
    have hcard : hfin.toFinset.card = (maximalIdeal R).spanFinrank := by
      have h := hs
      rw [Set.Finite.encard_eq_coe_toFinset_card hfin] at h
      exact_mod_cast h
    have h2 := VasiuICM.Foundations.embDim_le_card_of_span_eq_top (R := R) (t := hfin.toFinset)
      (by simpa using! hspan)
    rw [hcard] at h2
    exact h2

namespace IsRegularLocalRing

lemma of_spanFinrank_maximalIdeal_le [IsLocalRing R] [IsNoetherianRing R]
    (le : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim R) :
    IsRegularLocalRing R :=
  (isRegularLocalRing_iff _).mpr (le_antisymm le (ringKrullDim_le_spanFinrank_maximalIdeal R))

lemma iff_finrank_cotangentSpace [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔
      (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) = ringKrullDim R := by
  rw [isRegularLocalRing_iff, IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]

lemma of_ringEquiv {R : Type*} [CommRing R] [IsRegularLocalRing R] {R' : Type*} [CommRing R']
    (e : R ≃+* R') : IsRegularLocalRing R' := by
  haveI : IsLocalRing R' := e.isLocalRing
  haveI : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R e
  have hmax : (maximalIdeal R).map (e : R →+* R') = maximalIdeal R' :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  have hmax' : (maximalIdeal R').map (e.symm : R' →+* R) = maximalIdeal R := by
    rw [← hmax, Ideal.map_map]
    simp
  have hspan : (maximalIdeal R').spanFinrank = (maximalIdeal R).spanFinrank := by
    refine le_antisymm ?_ ?_
    · rw [← hmax]
      exact Ideal.spanFinrank_map_le_of_fg' _ _ ((maximalIdeal R).fg_of_isNoetherianRing)
    · rw [← hmax']
      exact Ideal.spanFinrank_map_le_of_fg' _ _ ((maximalIdeal R').fg_of_isNoetherianRing)
  rw [isRegularLocalRing_iff, hspan, ← ringKrullDim_eq_of_ringEquiv e]
  exact ‹IsRegularLocalRing R›.spanFinrank_maximalIdeal

/-- A local principal ideal domain — in particular a field or a discrete valuation ring — is a
regular local ring. -/
instance [IsLocalRing R] [IsDomain R] [IsPrincipalIdealRing R] : IsRegularLocalRing R := by
  by_cases isf : IsField R
  · letI := isf.toField
    simp [isRegularLocalRing_iff, maximalIdeal_eq_bot]
  · apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rcases IsPrincipalIdealRing.principal (maximalIdeal R) with ⟨x, hx⟩
    simpa only [(IsPrincipalIdealRing.ringKrullDim_eq_one R) isf,
      Nat.cast_le_one, ← Set.ncard_singleton x, hx] using
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)

end IsRegularLocalRing

/-- **A regular ring** (backport of Mathlib's `IsRegularRing`): a Noetherian ring all of whose
localizations at primes are regular local rings. -/
class IsRegularRing (R : Type*) [CommRing R] : Prop extends IsNoetherianRing R where
  isRegularLocalRing_localization (p : Ideal R) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p)

attribute [instance low] IsRegularRing.isRegularLocalRing_localization

variable {R} in
lemma isRegularRing_iff [IsNoetherianRing R] : IsRegularRing R ↔
    ∀ (p : Ideal R) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

lemma IsRegularRing.of_ringEquiv {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
    (e : R ≃+* R') [IsRegularRing R] :
    IsRegularRing R' := by
  haveI : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R e
  rw [isRegularRing_iff]
  intro p hp
  haveI : (p.comap (e : R →+* R')).IsPrime := Ideal.comap_isPrime _ _
  have hcompl : Submonoid.map (e : R →+* R') (p.comap (e : R →+* R')).primeCompl =
      p.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨e.symm x, by simpa using! hx, by simp⟩
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (p.comap (e : R →+* R')))
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p.comap (e : R →+* R')))
      (Localization.AtPrime p) e hcompl)

/-- A Dedekind domain is a regular ring. -/
instance (priority := low) [IsDedekindDomain R] : IsRegularRing R := by
  rw [isRegularRing_iff]
  intro p hp
  by_cases eqbot : p = ⊥
  · letI : Field (Localization.AtPrime p) := IsField.toField <| by
      simp [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, eqbot]
    infer_instance
  · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R eqbot
      (Localization.AtPrime p)
    infer_instance

/-- **Bridge to this project's regularity predicate**: the backported Mathlib notion implies
`VasiuICM.Foundations.IsRegularLocalRing`, i.e. Krull dimension equals embedding dimension. -/
theorem IsRegularLocalRing.toFoundations (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    VasiuICM.Foundations.IsRegularLocalRing R := by
  refine ⟨?_⟩
  have h := ‹IsRegularLocalRing R›.spanFinrank_maximalIdeal
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h
  exact h.symm

/-- **A regular local ring is a domain**, in the backported formulation: this is the project's
theorem `VasiuICM.Foundations.IsRegularLocalRing.isDomain` transported along the bridge. -/
theorem IsRegularLocalRing.isDomain' (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  haveI := IsRegularLocalRing.toFoundations R
  exact VasiuICM.Foundations.IsRegularLocalRing.isDomain R

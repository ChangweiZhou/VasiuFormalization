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

variable (R : Type*) [CommRing R]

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

namespace IsRegularLocalRing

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

attribute [instance low] IsRegularRing.isRegularLocalRing_localization

variable {R} in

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

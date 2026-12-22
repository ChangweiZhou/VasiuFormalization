/-
Compatibility lemmas for the Weil-extension closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).

The donor is built against a newer Mathlib (v4.33) than this project (v4.28).  This file supplies,
under the newer Mathlib names, the few lemmas the ported closure uses that the pinned Mathlib
does not have.  Each is proved here from the pinned API.
-/
import Mathlib

set_option autoImplicit false

section AssociatedPrimes

variable {R : Type*} [CommSemiring R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]

end AssociatedPrimes

/-- Newer-Mathlib lemma: an associated prime is the radical of the annihilator of an element
(in the pinned Mathlib it is that annihilator itself, and a prime ideal is radical). -/
theorem IsAssociatedPrime.eq_radical_colon {R : Type*} [CommSemiring R] {I : Ideal R}
    {M : Type*} [AddCommMonoid M] [Module R M] (h : IsAssociatedPrime I M) :
    ∃ z : M, I = ((⊥ : Submodule R M).colon {z}).radical :=
  Submodule.IsAssociatedPrime.eq_radical_colon h


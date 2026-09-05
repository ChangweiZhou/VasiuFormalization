import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
# Zariski-local criteria for units and for equality

Let `R` be a commutative ring and `s : Set R` a family of elements generating
the unit ideal, i.e. a cover of `Spec R` by the basic opens `D(a)`, `a ∈ s`.
Mathlib already provides the sheaf condition for the structure sheaf on such a
cover (`Localization.existsUnique_algebraMap_eq_of_span_eq_top`) and the
injectivity of `R → ∏ a : s, R[1/a]`
(`Localization.algebraMap_injective_of_span_eq_top`).

This module adds the missing local-to-global statement for *invertibility*:

* `isUnit_of_span_eq_top_of_isUnit_away`: an element which becomes a unit in
  every `R[1/a]` is already a unit in `R`.

Together with the two Mathlib results, this is exactly the input needed to prove
that a functor of the form "pairs of ring elements satisfying polynomial
relations, with a prescribed element invertible" is a Zariski sheaf; it is used
for the fine level-three moduli problem in
`RequestProject/Vasiu/StandardModularFineLevelThreeZariskiDescent.lean`.
-/

namespace ZariskiAwayDescent

/-- **Invertibility is Zariski-local.**  If `x : R` becomes invertible in the
localization `R[1/a]` for every member `a` of a family generating the unit
ideal, then `x` is invertible in `R`.

The proof extracts, for each `a`, a relation `a ^ (m + n) = x * (a ^ m * r)`
from an inverse of `x` in `R[1/a]`, so that a power of every `a` lies in the
principal ideal `(x)`; those powers again generate the unit ideal. -/
theorem isUnit_of_span_eq_top_of_isUnit_away {R : Type*} [CommRing R] (s : Set R)
    (hs : Ideal.span s = ⊤) (x : R)
    (h : ∀ a : s, IsUnit (algebraMap R (Localization.Away (a : R)) x)) : IsUnit x := by
  classical
  have key : ∀ a : s, ∃ n : ℕ, (a : R) ^ n ∈ Ideal.span ({x} : Set R) := by
    intro a
    obtain ⟨u, hu⟩ := h a
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (S := Localization.Away (a : R))
      (a : R) (↑u⁻¹ : Localization.Away (a : R))
    have hmul : (algebraMap R (Localization.Away (a : R))) (x * r)
        = (algebraMap R (Localization.Away (a : R))) ((a : R) ^ n) := by
      rw [map_mul, ← hr, ← hu, map_pow, ← mul_assoc,
        show (u : Localization.Away (a : R)) * (↑u⁻¹ : Localization.Away (a : R)) = 1 by simp,
        one_mul]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away (a : R))
      (a : R) hmul
    refine ⟨m + n, ?_⟩
    rw [Ideal.mem_span_singleton]
    exact ⟨(a : R) ^ m * r, by rw [pow_add, ← hm]; ring⟩
  choose n hn using key
  have htop : Ideal.span (Set.range fun a : s => (a : R) ^ n a) = ⊤ :=
    Ideal.span_range_pow_eq_top s hs n
  rw [← Ideal.span_singleton_eq_top (x := x), eq_top_iff, ← htop]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a, rfl⟩
  exact hn a

end ZariskiAwayDescent

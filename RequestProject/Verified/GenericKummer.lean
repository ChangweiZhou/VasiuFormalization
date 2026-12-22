import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import RequestProject.Verified.KummerValuation
import RequestProject.Verified.IntegralExtension

/-!
# Generic Kummer root forces exponent zero (Priority B)

This file strengthens the DVR-valued Kummer theorem of
`RequestProject.Verified.KummerValuation`
(`kummer_specialization_forces_exponent_zero`) to a root taken in the *fraction
field* `K = Frac(R)`, matching Vasiu's actual §6.8.1 situation, where the cover
is lifted only over the generic point.

## Mathematical content (Route 1: integrality)

Let `R` be an integrally closed DVR, `K = Frac(R)`, `π` a uniformizer, `u` a
unit, and `0 ≤ a < ℓ`.  Suppose `b ∈ K` satisfies `b^ℓ = u·π^a`.  Then `b` is a
root of the monic polynomial `X^ℓ - u·π^a`, hence integral over `R`; since `R`
is integrally closed, `b ∈ R`.  Applying the DVR-valued theorem
`kummer_specialization_forces_exponent_zero` gives `a = 0`.

This realizes the "generic root in `Frac(R)` ⇒ root in `R` ⇒ exponent zero"
segment of the vertical slice.
-/

open Polynomial IsDiscreteValuationRing

namespace VasiuICM.Verified

/-
**Priority B — a generic (fraction-field) Kummer root forces `a = 0`.**

Let `R` be an integrally closed discrete valuation ring, `K = FractionRing R`,
`π` a uniformizer, `u` a unit, `0 < ℓ` and `a < ℓ`.  If some `b ∈ K` satisfies
`b^ℓ = u·π^a` (with `u`, `π` mapped into `K`), then `a = 0`.

This is the fraction-field strengthening of
`kummer_specialization_forces_exponent_zero`, formalizing Vasiu's §6.8.1 passage
in which the cover is lifted only over the generic point.  Route 1 (integrality):
`b` is a root of the monic `X^ℓ - C (u·π^a)`, hence integral over `R`; `R`
integrally closed gives `b ∈ R`; then apply the DVR theorem.
-/
theorem generic_kummer_root_forces_exponent_zero
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π u : R} (hπ : Irreducible π) (hu : IsUnit u)
    {ℓ a : ℕ} (hℓ : 0 < ℓ) (halt : a < ℓ)
    (b : FractionRing R)
    (hb : b ^ ℓ =
      algebraMap R (FractionRing R) u * algebraMap R (FractionRing R) π ^ a) :
    a = 0 := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : R, algebraMap R (FractionRing R) b₀ = b := by
    convert IsIntegrallyClosed.isIntegral_iff.mp ( show IsIntegral R b from ?_ );
    refine' ⟨ Polynomial.X ^ ℓ - Polynomial.C ( u * π ^ a ), _, _ ⟩;
    · exact Polynomial.monic_X_pow_sub_C _ ( by positivity );
    · simp +decide [ hb ];
  have := kummer_specialization_forces_exponent_zero hπ hu hℓ ( show b₀ ^ ℓ = u * π ^ a from by simpa [ ← hb₀, ← map_pow, ← map_mul ] using! hb ) halt; aesop;

end VasiuICM.Verified
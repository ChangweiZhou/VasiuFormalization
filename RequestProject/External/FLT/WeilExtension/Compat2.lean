/-
Further compatibility lemmas for the Weil-extension closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).

Newer-Mathlib (v4.33) names used by the closure, proved here from the pinned Mathlib (v4.28).
Kept separate from `Compat` so that adding them does not rebuild the depth files.
-/
import Mathlib

set_option autoImplicit false

/-- Newer-Mathlib name: smoothness of ring maps respects isomorphisms. -/
theorem RingHom.Smooth.respectsIso : RingHom.RespectsIso RingHom.Smooth :=
  RingHom.Smooth.stableUnderComposition.respectsIso
    (fun e => RingHom.Smooth.of_bijective e.bijective)

section Height

variable {R : Type*} [CommRing R]

/-- Newer-Mathlib name: the height of a prime is the order-theoretic height of the point. -/
theorem PrimeSpectrum.height_eq_orderHeight (P : PrimeSpectrum R) :
    P.asIdeal.height = Order.height P := by
  rw [Ideal.height_eq_primeHeight]
  rfl

/-- Newer-Mathlib name: a prime has height zero iff it is minimal. -/
theorem Ideal.height_eq_zero_iff {p : Ideal R} [hp : p.IsPrime] :
    p.height = 0 ↔ p ∈ minimalPrimes R := by
  rw [Ideal.height_eq_primeHeight, Ideal.primeHeight, Order.height_eq_zero]
  constructor
  · intro h
    exact ⟨⟨hp, bot_le⟩, fun q hq hqp => h (b := (⟨q, hq.1⟩ : PrimeSpectrum R)) hqp⟩
  · intro h q hq
    exact h.2 ⟨q.2, bot_le⟩ hq

/-- Newer-Mathlib name: the height of a prime is bounded by the Krull dimension. -/
theorem Ideal.height_le_ringKrullDim_of_isPrime {I : Ideal R} [I.IsPrime] :
    (I.height : WithBot ℕ∞) ≤ ringKrullDim R :=
  Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

/-- Newer-Mathlib name: primes of finite height have finite height. -/
theorem Ideal.height_ne_top_of_isPrime {I : Ideal R} [I.IsPrime] [I.FiniteHeight] :
    I.height ≠ ⊤ :=
  Ideal.height_ne_top Ideal.IsPrime.ne_top'

end Height

import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Forwarding the unit-of-two hypothesis along algebra maps (Prompt 1, §6)

The Reynolds/averaging step of the simultaneous base-change invariant theorem
needs `2` to be a unit in the base ring `A'` over which the tensor lives.  In the
canonical tower the honest hypothesis is `hTwoV : IsUnit (2 : V)` at the source
`V`, and it is carried *forward* along the algebra maps

```
V → A → A_p → R
```

never reflected backward from a completed ring.  This module records the generic
one-step forwarding lemma (`isUnit_two_map`) and the specialization to a
localization at a prime (`isUnit_two_localization`), which discharge every
`IsUnit (2 : ·)` obligation downstream by repeated use of `IsUnit.map`.
-/

namespace VasiuICM.Conditional

/-- **Forwarding `IsUnit (2 : ·)` along a ring hom** (Prompt 1, §6).

If `2` is a unit in `S` and `f : S →+* T` is a ring homomorphism, then `2` is a
unit in `T`: apply `IsUnit.map` and rewrite `f 2 = 2` with `map_ofNat`. -/
theorem isUnit_two_map {S T : Type*} [Semiring S] [Semiring T] (f : S →+* T)
    (h : IsUnit (2 : S)) : IsUnit (2 : T) := by
  have := h.map f
  rwa [map_ofNat] at this

/-- **Forwarding `IsUnit (2 : ·)` along an algebra map** (Prompt 1, §6). -/
theorem isUnit_two_algebraMap (S : Type*) {T : Type*} [CommSemiring S] [Semiring T]
    [Algebra S T] (h : IsUnit (2 : S)) : IsUnit (2 : T) :=
  isUnit_two_map (algebraMap S T) h

/-- **`IsUnit (2 : A_p)` from `IsUnit (2 : A)`** (Prompt 1, §6).

Specialization to the localization at a prime `p`; the localization map is the
algebra map `A → A_p`. -/
theorem isUnit_two_localization {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime]
    (h : IsUnit (2 : A)) : IsUnit (2 : Localization.AtPrime p) :=
  isUnit_two_algebraMap A h

end VasiuICM.Conditional

import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Dvr
import Lean.Elab.Tactic.NormCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ext

/-!
# The localized base ring `ℤ_(p)`

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(arXiv `math/0307098`), §5.8.3, speaks of a **`ℤ_(p)`-lattice** `L` of a
rational symplectic space `W`, and of a form

```text
ψ : L ⊗ L → ℤ_(p).
```

This module formalizes that base ring, so that the good-lattice blueprint of
`RequestProject.Concrete.GoodLattice` is not silently downgraded to an
arbitrary `Submodule ℤ`.

`ℤ_(p)` is the localization of `ℤ` at the prime ideal `(p)`, i.e. the
localization at the multiplicative set of integers *not* divisible by `p`.  It
is a concrete, fixed ring here: no caller chooses it.

## Contents

* `VasiuICM.intPrimeCompl p hp` — the multiplicative set `ℤ ∖ (p)`;
* `VasiuICM.IntLocalizedAt p hp` — the ring `ℤ_(p)` itself;
* the canonical `ℤ_(p)`-algebra structure on `ℚ`, i.e. the inclusion
  `ℤ_(p) ↪ ℚ` along which a lattice sits inside a rational vector space;
* `VasiuICM.intLocalizedAt_algebraMap_injective` — that inclusion is injective,
  so `ℤ_(p)` really is a subring of `ℚ` and the lattice condition has content.
-/

namespace VasiuICM

open scoped Classical

variable {p : ℕ}

/-- The multiplicative set `ℤ ∖ (p)` of integers not divisible by the prime
`p`.  Localizing `ℤ` at it gives `ℤ_(p)` (Vasiu `math/0307098` §5.8.3). -/
def intPrimeCompl (p : ℕ) (hp : p.Prime) : Submonoid ℤ where
  carrier := {n : ℤ | ¬ ((p : ℤ) ∣ n)}
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    intro h
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  mul_mem' := by
    intro a b ha hb h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with h | h
    · exact ha h
    · exact hb h

@[simp] theorem mem_intPrimeCompl_iff (hp : p.Prime) (n : ℤ) :
    n ∈ intPrimeCompl p hp ↔ ¬ ((p : ℤ) ∣ n) := Iff.rfl

/-- The actual prime ideal `(p) ⊂ ℤ` underlying `ℤ_(p)`.  Keeping the proof of
primality attached to the object lets the localization API recognize the
concrete multiplicative set below as a prime complement. -/
def intPrimeIdeal (p : ℕ) (_hp : p.Prime) : Ideal ℤ :=
  Ideal.span {(p : ℤ)}

instance intPrimeIdeal_isPrime (p : ℕ) (hp : p.Prime) :
    (intPrimeIdeal p hp).IsPrime := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (Int.ideal_span_isMaximal_of_prime p).isPrime

/-- The explicitly defined integers not divisible by `p` are exactly the
prime complement of `(p)`. -/
theorem intPrimeCompl_eq_primeCompl (p : ℕ) (hp : p.Prime) :
    intPrimeCompl p hp = (intPrimeIdeal p hp).primeCompl := by
  ext n
  change (¬(p : ℤ) ∣ n) ↔ ¬n ∈ Ideal.span ({(p : ℤ)} : Set ℤ)
  rw [Ideal.mem_span_singleton]

/-- Every element of `ℤ ∖ (p)` is nonzero. -/
theorem intPrimeCompl_ne_zero (hp : p.Prime) {n : ℤ} (hn : n ∈ intPrimeCompl p hp) : n ≠ 0 := by
  rintro rfl
  exact hn (dvd_zero _)

/-- **`ℤ_(p)`** — the localization of `ℤ` at the prime `p`, as in Vasiu
`math/0307098` §5.8.3.  This is the base ring of a good lattice. -/
abbrev IntLocalizedAt (p : ℕ) (hp : p.Prime) : Type := Localization (intPrimeCompl p hp)

/-- `ℤ_(p)` is literally a localization at the prime ideal `(p)`, not merely
an abstract localization at a caller-chosen submonoid. -/
noncomputable instance instIsLocalizationAtPrimeIntLocalizedAt
    (p : ℕ) (hp : p.Prime) :
    IsLocalization.AtPrime (IntLocalizedAt p hp) (intPrimeIdeal p hp) := by
  change IsLocalization (intPrimeIdeal p hp).primeCompl (IntLocalizedAt p hp)
  rw [← intPrimeCompl_eq_primeCompl p hp]
  infer_instance

/-- Consequently `ℤ_(p)` is a local ring. -/
noncomputable instance instIsLocalRingIntLocalizedAt (p : ℕ) (hp : p.Prime) :
    IsLocalRing (IntLocalizedAt p hp) :=
  IsLocalization.AtPrime.isLocalRing _ (intPrimeIdeal p hp)

/-- Every element of `ℤ ∖ (p)` becomes a unit in `ℚ`. -/
theorem isUnit_ratCast_of_mem_intPrimeCompl (hp : p.Prime) (y : intPrimeCompl p hp) :
    IsUnit ((algebraMap ℤ ℚ) (y : ℤ)) := by
  refine isUnit_iff_ne_zero.mpr ?_
  simpa using! intPrimeCompl_ne_zero hp y.2

/-- The canonical inclusion `ℤ_(p) → ℚ`: a `ℤ_(p)`-lattice of a rational vector
space sits inside it along this map. -/
noncomputable def intLocalizedAtToRat (p : ℕ) (hp : p.Prime) : IntLocalizedAt p hp →+* ℚ :=
  IsLocalization.lift (isUnit_ratCast_of_mem_intPrimeCompl hp)

noncomputable instance instAlgebraIntLocalizedAtRat (p : ℕ) (hp : p.Prime) :
    Algebra (IntLocalizedAt p hp) ℚ :=
  RingHom.toAlgebra (intLocalizedAtToRat p hp)

theorem algebraMap_intLocalizedAt_rat_eq (p : ℕ) (hp : p.Prime) :
    (algebraMap (IntLocalizedAt p hp) ℚ) = intLocalizedAtToRat p hp := rfl

/-- `ℤ ⊆ ℤ_(p)`: the structure map of the localization is injective, because the
multiplicative set consists of nonzero integers. -/
theorem intLocalizedAt_structureMap_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (algebraMap ℤ (IntLocalizedAt p hp)) := by
  refine IsLocalization.injective (M := intPrimeCompl p hp) _ ?_
  intro n hn
  exact mem_nonZeroDivisors_of_ne_zero (intPrimeCompl_ne_zero hp hn)

/-- `ℤ_(p) → ℚ` is injective: `ℤ_(p)` is a subring of `ℚ`. -/
theorem intLocalizedAt_algebraMap_injective (p : ℕ) (hp : p.Prime) :
    Function.Injective (algebraMap (IntLocalizedAt p hp) ℚ) := by
  rw [algebraMap_intLocalizedAt_rat_eq, intLocalizedAtToRat]
  refine (IsLocalization.lift_injective_iff _).mpr ?_
  intro x y
  constructor
  · intro h
    have : x = y := intLocalizedAt_structureMap_injective p hp h
    rw [this]
  · intro h
    have : x = y := by exact_mod_cast h
    rw [this]

/-- The canonical inclusion `ℤ_(p) → ℚ` exhibits `ℚ` as the fraction field of
`ℤ_(p)`.  This is the algebraic input that lets generic-fibre uniqueness
theorems over a domain be applied to integral models over `ℤ_(p)`. -/
noncomputable instance instIsFractionRingIntLocalizedAtRat (p : ℕ) (hp : p.Prime) :
    IsFractionRing (IntLocalizedAt p hp) ℚ := by
  letI : FaithfulSMul (IntLocalizedAt p hp) ℚ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (intLocalizedAt_algebraMap_injective p hp)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _hy, hxy⟩ := IsFractionRing.div_surjective (A := ℤ) z
  refine ⟨algebraMap ℤ (IntLocalizedAt p hp) x,
    algebraMap ℤ (IntLocalizedAt p hp) y, ?_⟩
  simpa only [algebraMap_intLocalizedAt_rat_eq, intLocalizedAtToRat,
    IsLocalization.lift_eq] using hxy.symm

/-- `ℤ_(p)` is not the zero ring. -/
instance instNontrivialIntLocalizedAt (p : ℕ) (hp : p.Prime) :
    Nontrivial (IntLocalizedAt p hp) :=
  OreLocalization.nontrivial_iff.mpr (by simp)

/-- `ℤ_(p)` is an integral domain: only nonzero integers are inverted. -/
instance instIsDomainIntLocalizedAt (p : ℕ) (hp : p.Prime) :
    IsDomain (IntLocalizedAt p hp) :=
  IsLocalization.isDomain_localization fun _n hn =>
    mem_nonZeroDivisors_of_ne_zero (intPrimeCompl_ne_zero hp hn)

/-- `ℤ_(p)` is a Dedekind domain.  This is stability of Dedekind domains
under localization, applied to the localization of `ℤ` at integers not
divisible by `p`. -/
instance instIsDedekindDomainIntLocalizedAt (p : ℕ) (hp : p.Prime) :
    IsDedekindDomain (IntLocalizedAt p hp) :=
  IsLocalization.isDedekindDomain
    (A := ℤ) (M := intPrimeCompl p hp)
      (fun _n hn => mem_nonZeroDivisors_of_ne_zero
        (intPrimeCompl_ne_zero hp hn)) (IntLocalizedAt p hp)

end VasiuICM

#print axioms VasiuICM.instIsFractionRingIntLocalizedAtRat
#print axioms VasiuICM.instIsDedekindDomainIntLocalizedAt
#print axioms VasiuICM.intLocalizedAt_algebraMap_injective

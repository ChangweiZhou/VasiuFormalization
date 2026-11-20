import Mathlib

/-!
# Mathlib v4.33 → v4.28 compatibility layer for the Artin-reciprocity port

The FLT donor (`anthropics/fermats-last-theorem` at `6e837e75`) is written against Mathlib
`db584cd6` (v4.33).  This file backports, under their v4.33 names, the small pieces of later
Mathlib API that the ported closure uses and that the pinned Mathlib v4.28 lacks.  Each item
records the Mathlib v4.33 source file it mirrors (Apache-2.0, Mathlib contributors).  The
definitions are chosen definitionally equal to the v4.33 ones so that the donor proofs, which
pass these predicates to v4.28 lemmas stated with the older spelling, still typecheck.
-/

namespace Function

variable {α M : Type*} [One M]

/-- The function `f` has finite multiplicative support.
(Backport of `Mathlib/Algebra/FiniteSupport/Defs.lean`.) -/
@[to_additive /-- The function `f` has finite support. -/]
def HasFiniteMulSupport (f : α → M) : Prop := f.mulSupport.Finite

@[to_additive]
lemma hasFiniteMulSupport_one : HasFiniteMulSupport fun _ : α ↦ (1 : M) := by
  simp [HasFiniteMulSupport]

end Function

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {ι : Type*}

/-- Backport of `IsDedekindDomain.HeightOneSpectrum.inf_pow_eq_prod`
(`Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`, v4.33), derived from the v4.28
lemma `IsDedekindDomain.inf_prime_pow_eq_prod`. -/
theorem HeightOneSpectrum.inf_pow_eq_prod (s : Finset ι) (e : ι → ℕ)
    (f : ι → HeightOneSpectrum R) (coprime : ∀ᵉ (i ∈ s) (j ∈ s), i ≠ j → f i ≠ f j) :
    (s.inf fun i => (f i).asIdeal ^ e i) = ∏ i ∈ s, (f i).asIdeal ^ e i :=
  IsDedekindDomain.inf_prime_pow_eq_prod s (fun i => (f i).asIdeal) e
    (fun i _ => (f i).prime)
    (fun i hi j hj hij h => coprime i hi j hj hij (HeightOneSpectrum.ext h))

end IsDedekindDomain

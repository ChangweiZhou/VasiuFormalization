import Mathlib

/-!
# Flatness makes the generic locus dense

This file supplies the *flatness* half of the geometric input of Va3 6.2.3's
field `N` (see `RequestProject/Conditional/Va3NormalFlatClopenExtensionFromInputs.lean`),
in its affine form: over a base ring `O` and for a **flat** `O`-algebra `A`, the
locus in `Spec A` where a nonzerodivisor `ϖ` of `O` is invertible is dense.  For
`O` a discrete valuation ring with uniformizer `ϖ` this is the statement that no
irreducible component of a flat `O`-scheme lies in the special fibre, i.e. that
the generic fibre is dense — Va3's "flatness rules out vertical components".

## Contents (no `sorry`, no new axioms)

* `isSMulRegular_pow_of_flat` — a power of a nonzerodivisor of `O` acts
  injectively on a flat `O`-module.
* `not_isNilpotent_mul_algebraMap_of_flat` — if `a ∈ A` is not nilpotent then
  neither is `a * ϖ`.
* `dense_basicOpen_algebraMap_of_flat` — the locus `D(ϖ) ⊆ Spec A` is dense.
-/

open PrimeSpectrum

namespace VasiuICM.Foundations

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]

/-- A power of a nonzerodivisor of the base acts injectively on a flat algebra. -/
theorem isSMulRegular_pow_of_flat [Module.Flat O A] {ϖ : O} (hϖ : ϖ ∈ nonZeroDivisors O)
    (n : ℕ) : IsSMulRegular A (ϖ ^ n) :=
  Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem hϖ n)

/-- Over a flat algebra, multiplying a non-nilpotent element by (the image of) a
nonzerodivisor of the base keeps it non-nilpotent. -/
theorem not_isNilpotent_mul_algebraMap_of_flat [Module.Flat O A] {ϖ : O}
    (hϖ : ϖ ∈ nonZeroDivisors O) {a : A} (ha : ¬ IsNilpotent a) :
    ¬ IsNilpotent (a * algebraMap O A ϖ) := by
  rintro ⟨n, hn⟩
  refine ha ⟨n, ?_⟩
  have hmul : (ϖ ^ n) • a ^ n = 0 := by
    rw [Algebra.smul_def]
    rw [mul_pow] at hn
    rw [map_pow]
    rw [mul_comm]
    exact hn
  have := isSMulRegular_pow_of_flat (O := O) (A := A) hϖ n
  have h0 : (ϖ ^ n) • a ^ n = (ϖ ^ n) • (0 : A) := by simpa using! hmul
  exact this h0

/-- **The invertibility locus of a nonzerodivisor of the base is dense in a flat
algebra.**  This is the affine form of "a flat scheme over a discrete valuation
ring has dense generic fibre": no irreducible component is contained in the
special fibre. -/
theorem dense_basicOpen_algebraMap_of_flat [Module.Flat O A] {ϖ : O}
    (hϖ : ϖ ∈ nonZeroDivisors O) :
    Dense ((basicOpen (algebraMap O A ϖ) : Set (PrimeSpectrum A))) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨V, ⟨a, rfl⟩, haU, hVsub⟩ :=
    (isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open hUne.choose_spec hU
  have hane : ¬ IsNilpotent a := by
    intro hnil
    have : (basicOpen a : Set (PrimeSpectrum A)) = ∅ := by
      rw [← TopologicalSpace.Opens.coe_bot, (basicOpen_eq_bot_iff a).2 hnil]
    exact (this ▸ haU : (hUne.choose ∈ (∅ : Set (PrimeSpectrum A))))
  have hnil : ¬ IsNilpotent (a * algebraMap O A ϖ) :=
    not_isNilpotent_mul_algebraMap_of_flat hϖ hane
  have hne : (basicOpen (a * algebraMap O A ϖ) : Set (PrimeSpectrum A)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    refine hnil ((basicOpen_eq_bot_iff _).1 ?_)
    exact TopologicalSpace.Opens.ext (by simpa using! hempty)
  obtain ⟨x, hx⟩ := hne
  rw [basicOpen_mul] at hx
  exact ⟨x, hVsub hx.1, hx.2⟩

end VasiuICM.Foundations

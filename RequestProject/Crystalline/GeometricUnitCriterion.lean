import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Detecting coordinate units over arbitrary coefficient rings

The independence and tangent denominators of an intrinsic level marking
can be checked in residue fields. This unit criterion requires no
reducedness hypothesis; it therefore also applies to nonreduced bases.
-/

noncomputable section
universe u

namespace VasiuICM

/-- Nonvanishing under every field-valued point forces a coefficient to be a unit. -/
theorem isUnit_of_field_maps_ne_zero {R : Type u} [CommRing R] (a : R)
    (h : ∀ (K : Type u) [Field K] (f : R →+* K), f a ≠ 0) : IsUnit a := by
  by_contra ha
  have hproper : Ideal.span ({a} : Set R) ≠ ⊤ := by
    intro htop
    exact ha (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({a} : Set R)) hproper
  letI : M.IsMaximal := hM
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  apply h (R ⧸ M) (Ideal.Quotient.mk M)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (Set.mem_singleton a)))

end VasiuICM

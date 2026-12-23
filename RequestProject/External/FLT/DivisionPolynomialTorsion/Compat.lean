/-
Mathlib 4.28 compatibility for the pinned Anthropic FLT EDS port.
Adapted 2026-10-08 from Definitions/Def_Compat_Mathlib430.lean, Block E,
commit 6e837e75355538c7f80bab5b956861e86c4eacc2 (Apache-2.0).
Modification: alias existing 4.28 predicates and lemmas instead of copying
the later compatibility definitions or unrelated representation-theory APIs.
See LICENSE, NOTICE, and ATTRIBUTION.md in this directory.
-/
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Tactic.LinearCombination

/-! Mathlib v4.34 renamed these predicates and restated them (`IsEllipticSequence` through
`IsEllipticNet.rel`, `IsDvdSequence` over all integer divisors). To keep every statement of
this port unchanged, the primed predicates are now the Mathlib v4.28 definitions, copied
verbatim (Mathlib, Apache-2.0), instead of aliases. -/

universe u
variable {R : Type u} [CommRing R]

/-- Mathlib v4.28 `IsEllSequence`. -/
def IsEllSequence' (W : ℤ → R) : Prop :=
  ∀ m n r : ℤ, W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

/-- Mathlib v4.28 `IsDivSequence`. -/
def IsDivSequence' (W : ℤ → R) : Prop :=
  ∀ m n : ℕ, m ∣ n → W m ∣ W n

/-- Mathlib v4.28 `IsEllDivSequence`. -/
def IsEllDivSequence' (W : ℤ → R) : Prop :=
  IsEllSequence' W ∧ IsDivSequence' W

lemma isEllSequence'_id : IsEllSequence' id :=
  fun _ _ _ => by simp_rw [id_eq]; ring1
lemma isDivSequence'_id : IsDivSequence' id :=
  fun _ _ => Int.ofNat_dvd.mpr
theorem isEllDivSequence'_id : IsEllDivSequence' id :=
  ⟨isEllSequence'_id, isDivSequence'_id⟩

variable {W : ℤ → R}
lemma IsEllSequence'.smul (h : IsEllSequence' W) (x : R) : IsEllSequence' (x • W) :=
  fun m n r => by
    linear_combination (norm := (simp_rw [Pi.smul_apply, smul_eq_mul]; ring1)) x ^ 4 * h m n r
lemma IsDivSequence'.smul (h : IsDivSequence' W) (x : R) : IsDivSequence' (x • W) :=
  fun m n r => mul_dvd_mul_left x <| h m n r
lemma IsEllDivSequence'.smul (h : IsEllDivSequence' W) (x : R) : IsEllDivSequence' (x • W) :=
  ⟨h.left.smul x, h.right.smul x⟩

import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LocalRing_PrincipalUnits
import RequestProject.External.FLT.Artin.Theorems.Thm_IsDiscreteValuationRing_relIndex_principalUnits_succ
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_IsDiscreteValuationRing_relIndex_principalUnits_add.lean` (source SHA-256 `a052447f76816a17b0fa53d1c7f95d2140b345d645cb445890e9c52bb6666c52`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_IsDiscreteValuationRing_relIndex_principalUnits_add

set_option autoImplicit false
open IsLocalRing

open IsLocalRing in
theorem solution {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (principalUnits R (k + n)).relIndex (principalUnits R k) = Nat.card (IsLocalRing.ResidueField R) ^ n := by
  induction n with
  | zero => rw [add_zero, pow_zero, Subgroup.relIndex_self]
  | succ n ih =>
    rw [pow_succ, ← ih, ← add_assoc,
      ← IsDiscreteValuationRing.relIndex_principalUnits_succ (R := R) (k := k + n) (by omega), mul_comm]
    exact (Subgroup.relIndex_mul_relIndex _ _ _
      (principalUnits_antitone (Nat.le_succ _)) (principalUnits_antitone (Nat.le_add_right k n))).symm

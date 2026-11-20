import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LocalRing_PrincipalUnits
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_IsLocalRing_exists_mem_principalUnits_coe_sub_one_eq.lean` (source SHA-256 `c746e94d3d8545926a172977143d5dceb56e395dee427554a377c12de3acecaf`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_IsLocalRing_exists_mem_principalUnits_coe_sub_one_eq

set_option autoImplicit false
open IsLocalRing

open IsLocalRing in
theorem solution {R : Type*} [CommRing R] [IsLocalRing R]
    {k : ℕ} (hk : 1 ≤ k) {x : R} (hx : x ∈ maximalIdeal R ^ k) :
    ∃ u ∈ principalUnits R k, (u : R) - 1 = x := by
  have hx1 : x ∈ maximalIdeal R := Ideal.pow_le_self (by omega) hx
  have hunit : IsUnit (1 + x) := by
    have h := isUnit_one_sub_self_of_mem_nonunits (-x) ((maximalIdeal R).neg_mem hx1)
    rwa [sub_neg_eq_add] at h
  refine ⟨hunit.unit, ?_, ?_⟩
  · rw [mem_principalUnits_iff, IsUnit.unit_spec, add_sub_cancel_left]; exact hx
  · rw [IsUnit.unit_spec, add_sub_cancel_left]

import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LocalRing_PrincipalUnits
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_IsDiscreteValuationRing_eq_one_of_pow_eq_one_of_mem_principalUnits

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_IsDiscreteValuationRing_eq_one_of_pow_eq_one_of_mem_principalUnits.lean` (source SHA-256 `4be65c1d7570865f275debc81c6ebfc47cdc7e7e925856840ba6599f5ba787f1`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open IsLocalRing
theorem IsDiscreteValuationRing.eq_one_of_pow_eq_one_of_mem_principalUnits {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    {n : ℕ} {e : ℕ} (hne : Ideal.span {(n : R)} = IsLocalRing.maximalIdeal R ^ e)
    {k : ℕ} (hk : e < k) {ζ : Rˣ} (hζ : ζ ∈ principalUnits R k) (hζn : ζ ^ n = 1) : ζ = 1 := by p2m_exact_reverting @_root_.P2MW.S_IsDiscreteValuationRing_eq_one_of_pow_eq_one_of_mem_principalUnits.solution

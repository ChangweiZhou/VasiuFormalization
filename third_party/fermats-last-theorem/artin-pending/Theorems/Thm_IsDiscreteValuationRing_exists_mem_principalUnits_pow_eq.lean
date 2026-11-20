import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LocalRing_PrincipalUnits
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_IsDiscreteValuationRing_exists_mem_principalUnits_pow_eq

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_IsDiscreteValuationRing_exists_mem_principalUnits_pow_eq.lean` (source SHA-256 `9ce4e919f565112f7093bf5a857b5dd471f828f2909c30af6dbd0eea4d44ad6a`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open IsLocalRing
theorem IsDiscreteValuationRing.exists_mem_principalUnits_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {n : ℕ} (hn : 0 < n) {e : ℕ} (hne : Ideal.span {(n : R)} = IsLocalRing.maximalIdeal R ^ e)
    {k : ℕ} (hk : e < k) {w : Rˣ} (hw : w ∈ principalUnits R (k + e)) :
    ∃ u ∈ principalUnits R k, u ^ n = w := by p2m_exact_reverting @_root_.P2MW.S_IsDiscreteValuationRing_exists_mem_principalUnits_pow_eq.solution

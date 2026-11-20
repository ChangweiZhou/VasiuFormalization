import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_IsDiscreteValuationRing_index_range_powMonoidHom_units_eq

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_IsDiscreteValuationRing_index_range_powMonoidHom_units_eq.lean` (source SHA-256 `018b3645aff6c314542e0630cf291a108ce7539ef323277b5791ed06b179fc6b`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
attribute [-simp] IsLocalRing.principalUnits_zero

set_option autoImplicit false
theorem IsDiscreteValuationRing.index_range_powMonoidHom_units_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] {n : ℕ} (hn : (n : R) ≠ 0) :
    (powMonoidHom n : Rˣ →* Rˣ).range.index
      = Nat.card (rootsOfUnity n R) * Nat.card (R ⧸ Ideal.span {(n : R)}) := by p2m_exact_reverting @_root_.P2MW.S_IsDiscreteValuationRing_index_range_powMonoidHom_units_eq.solution

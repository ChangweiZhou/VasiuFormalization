import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aLocalCFT_herbrandQuotient_eq_one_of_cohTrivial_finiteIndex

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aLocalCFT_herbrandQuotient_eq_one_of_cohTrivial_finiteIndex.lean` (source SHA-256 `ba1bd07449974955926a83a8925cd4ea4a6206d8ebe2b9a0a05f944910ec9df8`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

theorem M4aLocalCFT.herbrandQuotient_eq_one_of_cohTrivial_finiteIndex
    {M : Type*} [CommGroup M] (D N : M →* M)
    (hDN : ∀ x, D (N x) = 1) (hND : ∀ x, N (D x) = 1)
    (V : Subgroup M) [V.FiniteIndex]
    (hDV : ∀ v ∈ V, D v ∈ V) (hNV : ∀ v ∈ V, N v ∈ V)
    (h0 : ∀ v ∈ V, D v = 1 → ∃ w ∈ V, N w = v)
    (h1 : ∀ v ∈ V, N v = 1 → ∃ w ∈ V, D w = v) :
    Nat.card (D.ker ⧸ (N.range.subgroupOf D.ker)) =
      Nat.card (N.ker ⧸ (D.range.subgroupOf N.ker)) ∧
    Nat.card (D.ker ⧸ (N.range.subgroupOf D.ker)) ≠ 0 := by p2m_exact_reverting @_root_.P2MW.S_M4aLocalCFT_herbrandQuotient_eq_one_of_cohTrivial_finiteIndex.solution

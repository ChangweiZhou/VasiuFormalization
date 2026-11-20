import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_Rep_nonempty_tate_addEquiv_elementwise

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_Rep_nonempty_tate_addEquiv_elementwise.lean` (source SHA-256 `47615c7e5f733353323a26d62f600dca777de60baa79efa4bc2ee1a59f03b2b6`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.nonempty_tate_addEquiv_elementwise
    {G M : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (D N : M →* M)
    (hD : ∀ x, D x = g • x / x) (hN : ∀ x, N x = ∏ h : G, h • x) :
    Nonempty ((Rep.ofMulDistribMulAction G M).tateH0 ≃+ Additive (D.ker ⧸ N.range.subgroupOf D.ker)) ∧
    Nonempty ((Rep.ofMulDistribMulAction G M).tateHneg1 ≃+ Additive (N.ker ⧸ D.range.subgroupOf N.ker)) := by p2m_exact_reverting @_root_.P2MW.S_Rep_nonempty_tate_addEquiv_elementwise.solution

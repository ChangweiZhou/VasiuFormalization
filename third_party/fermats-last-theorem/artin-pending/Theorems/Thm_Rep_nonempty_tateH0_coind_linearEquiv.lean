import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_Rep_nonempty_tateH0_coind_linearEquiv

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_Rep_nonempty_tateH0_coind_linearEquiv.lean` (source SHA-256 `6dd7de8dd7039e64377fedf9f1c6c2b9f6be95194c21d33107eee65a26030f1c`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open CategoryTheory Rep
theorem Rep.nonempty_tateH0_coind_linearEquiv {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (S : Subgroup G) [Fintype S] (B : Rep k S) :
    Nonempty ((Rep.coind S.subtype B).tateH0 ≃ₗ[k] B.tateH0) := by p2m_exact_reverting @_root_.P2MW.S_Rep_nonempty_tateH0_coind_linearEquiv.solution

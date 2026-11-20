import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_M4aLocalCFT_VocabDefs
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aLocalCFT_fieldUnitsDecomp_card_tateH0_eq_card

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aLocalCFT_fieldUnitsDecomp_card_tateH0_eq_card.lean` (source SHA-256 `7b12b1a00d9740991a5a0f539febbd1eed21c6a9e59556f38768247dbcc32507`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

theorem M4aLocalCFT.fieldUnitsDecomp_card_tateH0_eq_card
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal (A : Type _)) A]
    [Finite (IsLocalRing.ResidueField A)]
    [Finite (A.decompositionSubgroup K)]
    (g : A.decompositionSubgroup K) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Nat.card ((M4aLocalCFT.fieldUnitsDerive A g).ker ⧸
      ((M4aLocalCFT.fieldUnitsNorm (K := K) A).range.subgroupOf (M4aLocalCFT.fieldUnitsDerive A g).ker)) =
    Nat.card (A.decompositionSubgroup K) := by p2m_exact_reverting @_root_.P2MW.S_M4aLocalCFT_fieldUnitsDecomp_card_tateH0_eq_card.solution

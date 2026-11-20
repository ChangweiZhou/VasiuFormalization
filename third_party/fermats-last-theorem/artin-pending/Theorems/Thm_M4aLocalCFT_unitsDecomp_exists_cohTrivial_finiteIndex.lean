import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_M4aLocalCFT_VocabDefs
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aLocalCFT_unitsDecomp_exists_cohTrivial_finiteIndex

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aLocalCFT_unitsDecomp_exists_cohTrivial_finiteIndex.lean` (source SHA-256 `18896f07a5988c5ae66643e17742b4600b0140f7621aab889685524978fc226d`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

theorem M4aLocalCFT.unitsDecomp_exists_cohTrivial_finiteIndex
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal (A : Type _)) A]
    [Finite (IsLocalRing.ResidueField A)]
    [Finite (A.decompositionSubgroup K)]
    (g : A.decompositionSubgroup K) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∃ V : Subgroup Aˣ, V.FiniteIndex ∧
      (∀ s : A.decompositionSubgroup K, ∀ v ∈ V, M4aLocalCFT.unitsAct A s v ∈ V) ∧
      (∀ v ∈ V, M4aLocalCFT.unitsDerive A g v = 1 →
        ∃ w ∈ V, M4aLocalCFT.unitsNorm (K := K) A w = v) ∧
      (∀ v ∈ V, M4aLocalCFT.unitsNorm (K := K) A v = 1 →
        ∃ w ∈ V, M4aLocalCFT.unitsDerive A g w = v) := by p2m_exact_reverting @_root_.P2MW.S_M4aLocalCFT_unitsDecomp_exists_cohTrivial_finiteIndex.solution

import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_M4aLocalCFT_VocabDefs
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aLocalCFT_unitsDecomp_herbrandQuotient_eq_one

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aLocalCFT_unitsDecomp_herbrandQuotient_eq_one.lean` (source SHA-256 `f2ddbee9735df2d4662e1d62db7bea1fc0e90c899b1a7a14b06013dd1a9b49b0`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
namespace M4aLocalCFT

section LocalUnitCohomology

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (A : ValuationSubring L) [IsDiscreteValuationRing A]
variable [IsAdicComplete (IsLocalRing.maximalIdeal (A : Type _)) A]
variable [Finite (IsLocalRing.ResidueField A)]
variable [Finite (A.decompositionSubgroup K)] [IsCyclic (A.decompositionSubgroup K)]

variable (K) in

theorem unitsDecomp_herbrandQuotient_eq_one
    (g : A.decompositionSubgroup K) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Nat.card ((unitsDerive A g).ker ⧸
      ((unitsNorm (K := K) A).range.subgroupOf (unitsDerive A g).ker)) =
    Nat.card ((unitsNorm (K := K) A).ker ⧸
      ((unitsDerive A g).range.subgroupOf (unitsNorm (K := K) A).ker)) ∧
    Nat.card ((unitsDerive A g).ker ⧸
      ((unitsNorm (K := K) A).range.subgroupOf (unitsDerive A g).ker)) ≠ 0 := by p2m_exact_reverting @_root_.P2MW.S_M4aLocalCFT_unitsDecomp_herbrandQuotient_eq_one.solution

end LocalUnitCohomology

end M4aLocalCFT

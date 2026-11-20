import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_M4aLocalCFT_VocabDefs
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aLocalCFT_unitsDecomp_cohTrivial_of_inertia_eq_bot

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aLocalCFT_unitsDecomp_cohTrivial_of_inertia_eq_bot.lean` (source SHA-256 `450d50cb9685b5524bebc0929c1a8802c4a104fb6ce1a193d47db284d26630d9`).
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

theorem unitsDecomp_cohTrivial_of_inertia_eq_bot
    (g : A.decompositionSubgroup K) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hur : A.inertiaSubgroup K = ⊥) :
    (unitsDerive A g).ker ≤ (unitsNorm (K := K) A).range ∧
    (unitsNorm (K := K) A).ker ≤ (unitsDerive A g).range := by p2m_exact_reverting @_root_.P2MW.S_M4aLocalCFT_unitsDecomp_cohTrivial_of_inertia_eq_bot.solution

end LocalUnitCohomology

end M4aLocalCFT

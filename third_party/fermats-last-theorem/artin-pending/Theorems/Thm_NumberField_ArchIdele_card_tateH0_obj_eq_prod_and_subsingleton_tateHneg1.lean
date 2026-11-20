import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_ArchimedeanIdeleModule
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.lean` (source SHA-256 `2975b2a51f65592650aac0c4224a5533fafaf078ad200b3f0b6a06a64190aa0b`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open NumberField
open scoped NumberField.InfPlaceDecomp
theorem NumberField.ArchIdele.card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1 (E K : Type) [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] :
    Nat.card (NumberField.ArchIdele.obj E K).tateH0 =
      ∏ v : InfinitePlace E, Nat.card (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v)) ∧
    Subsingleton (NumberField.ArchIdele.obj E K).tateHneg1 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.solution

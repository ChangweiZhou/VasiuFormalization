import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_ArchimedeanIdeleModule
import RequestProject.External.FLT.Artin.Theorems.Thm_GroupCohomology_RepPi_natCard_tateH0_obj_eq_prod_of_subsingleton
import RequestProject.External.FLT.Artin.Theorems.Thm_GroupCohomology_RepPi_subsingleton_tateHneg1_obj
import RequestProject.External.FLT.Artin.Theorems.Thm_Rep_nonempty_tateH0_coind_linearEquiv
import RequestProject.External.FLT.Artin.Theorems.Thm_Rep_nonempty_tateHneg1_coind_linearEquiv
import RequestProject.External.FLT.Artin.Theorems.Thm_NumberField_InfPlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1.lean` (source SHA-256 `be669e3783dd51721a5b74319908d7b4a2de8d96a752caa13afd44615b190d2f`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1

set_option autoImplicit false
open NumberField CategoryTheory
open scoped NumberField.InfPlaceDecomp

theorem solution (E K : Type) [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] :
    Nat.card (NumberField.ArchIdele.obj E K).tateH0 =
      ∏ v : InfinitePlace E, Nat.card (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v)) ∧
    Subsingleton (NumberField.ArchIdele.obj E K).tateHneg1 := by
  classical

  have harch : ∀ v : InfinitePlace E,
      Nat.card (NumberField.ArchIdele.fibre E K v).tateH0 =
        Nat.card (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v)) ∧
      Subsingleton (NumberField.ArchIdele.fibre E K v).tateHneg1 := by
    intro v
    obtain ⟨e0⟩ := Rep.nonempty_tateH0_coind_linearEquiv (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v))
      (NumberField.InfPlaceDecomp.localUnits E K (NumberField.ArchIdele.above E K v))
    obtain ⟨e1⟩ := Rep.nonempty_tateHneg1_coind_linearEquiv (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v))
      (NumberField.InfPlaceDecomp.localUnits E K (NumberField.ArchIdele.above E K v))
    have hT := NumberField.InfPlaceDecomp.card_tateH0_units_eq_card_and_subsingleton_tateHneg1 E K (NumberField.ArchIdele.above E K v)
    exact ⟨(Nat.card_congr e0.toEquiv).trans hT.1, e1.toEquiv.subsingleton_congr.2 hT.2⟩

  refine ⟨?_, ?_⟩
  · rw [GroupCohomology.RepPi.natCard_tateH0_obj_eq_prod_of_subsingleton (NumberField.ArchIdele.fibre E K) Finset.univ
        (fun v hv => absurd (Finset.mem_univ v) hv)]
    exact Finset.prod_congr rfl fun v _ => (harch v).1
  · exact GroupCohomology.RepPi.subsingleton_tateHneg1_obj (NumberField.ArchIdele.fibre E K) fun v => (harch v).2

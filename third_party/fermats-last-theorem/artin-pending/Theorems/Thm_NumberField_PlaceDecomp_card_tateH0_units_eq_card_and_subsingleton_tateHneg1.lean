import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_PlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_PlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1.lean` (source SHA-256 `8a18e83e06181e807edd1e8fb95b7dd197074640150e3b331ac6e9f1014bc4df`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped NumberField.PlaceDecomp
theorem NumberField.PlaceDecomp.card_tateH0_units_eq_card_and_subsingleton_tateHneg1 (E K : Type) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : HeightOneSpectrum (𝓞 K))
    [Fintype (NumberField.PlaceDecomp.decomp E K w)] [IsCyclic (NumberField.PlaceDecomp.decomp E K w)] :
    Nat.card (Rep.ofMulDistribMulAction (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)ˣ).tateH0 =
      Nat.card (NumberField.PlaceDecomp.decomp E K w) ∧
    Subsingleton (Rep.ofMulDistribMulAction (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)ˣ).tateHneg1 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_PlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1.solution

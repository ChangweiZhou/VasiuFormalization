import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.Artin.Definitions.Def_GroupCohomology_TateCohomology
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_PlaceDecomp_subsingleton_tate_integerUnits_of_unramified

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_PlaceDecomp_subsingleton_tate_integerUnits_of_unramified.lean` (source SHA-256 `f51e27edb97f9c04f88bf8080aa08243fb06924af1b7be68fe406e9692ee38a4`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped NumberField.PlaceDecomp
theorem NumberField.PlaceDecomp.subsingleton_tate_integerUnits_of_unramified (E K : Type) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : HeightOneSpectrum (𝓞 K))
    [Fintype (NumberField.PlaceDecomp.decomp E K w)] [IsCyclic (NumberField.PlaceDecomp.decomp E K w)]
    (hur : ∀ σ : NumberField.PlaceDecomp.decomp E K w,
      (∀ a : w.adicCompletionIntegers K, σ • a - a ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers K)) → σ = 1) :
    Subsingleton (Rep.ofMulDistribMulAction (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletionIntegers K)ˣ).tateH0 ∧
    Subsingleton (Rep.ofMulDistribMulAction (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletionIntegers K)ˣ).tateHneg1 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_PlaceDecomp_subsingleton_tate_integerUnits_of_unramified.solution

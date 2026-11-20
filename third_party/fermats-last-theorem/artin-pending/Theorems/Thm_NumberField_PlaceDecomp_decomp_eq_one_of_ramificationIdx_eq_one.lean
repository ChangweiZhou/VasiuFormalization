import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one.lean` (source SHA-256 `da97ea8284fe25d4bdcef2a640d2ad5318aa2cfb29caf0a33a6fecdcdd42fc95`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped NumberField.PlaceDecomp
theorem NumberField.PlaceDecomp.decomp_eq_one_of_ramificationIdx_eq_one (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] [IsGalois E K] (w : HeightOneSpectrum (𝓞 K))
    (hw : (w.under (𝓞 E)).asIdeal.ramificationIdx' w.asIdeal = 1)
    (σ : NumberField.PlaceDecomp.decomp E K w)
    (hσ : ∀ a : w.adicCompletionIntegers K, σ • a - a ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers K)) :
    σ = 1 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one.solution

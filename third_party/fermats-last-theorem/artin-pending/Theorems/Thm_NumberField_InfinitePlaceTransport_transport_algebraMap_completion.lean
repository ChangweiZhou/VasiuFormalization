import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_InfinitePlaceTransport
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_InfinitePlaceTransport_transport_algebraMap_completion.lean` (source SHA-256 `2d038f0a21a685d2ffc78ec77901fbdf0de37a1829b47fd308b45cb0d3d03601`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open scoped NumberField.LiesOver
theorem NumberField.InfinitePlaceTransport.transport_algebraMap_completion (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (v : NumberField.InfinitePlace K) {w w' : NumberField.InfinitePlace L}
    [w.1.LiesOver v.1] [w'.1.LiesOver v.1] (h : σ • w = w') (y : v.Completion) :
    NumberField.InfinitePlaceTransport.transport σ h (algebraMap v.Completion w.Completion y)
      = algebraMap v.Completion w'.Completion y := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion.solution

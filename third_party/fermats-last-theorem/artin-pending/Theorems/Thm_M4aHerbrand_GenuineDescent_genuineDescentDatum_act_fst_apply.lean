import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_InfinitePlaceTransport
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_GenuineDescent
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_fst_apply

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_fst_apply.lean` (source SHA-256 `107c7b9093a2a35667b8b347f7f52ddd6c008cf564f73be0282598b927607b97`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem M4aHerbrand.GenuineDescent.genuineDescentDatum_act_fst_apply (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L)
    (x : NumberField.AdeleRing (NumberField.RingOfIntegers L) L)
    {w w' : NumberField.InfinitePlace L} (h : σ • w = w') :
    ((M4aHerbrand.GenuineDescent.genuineDescentDatum K L).act σ x).1 w'
      = NumberField.InfinitePlaceTransport.transport σ h (x.1 w) := by p2m_exact_reverting @_root_.P2MW.S_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_fst_apply.solution

import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceTransport
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_GenuineDescent
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_snd_apply

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_snd_apply.lean` (source SHA-256 `2a2580cfdc386fb82af62707e268bf0bc73363b37e8ad8d8ab58fcd880bcbed8`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open scoped NumberField.PlaceTransport
theorem M4aHerbrand.GenuineDescent.genuineDescentDatum_act_snd_apply (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L)
    (x : NumberField.AdeleRing (NumberField.RingOfIntegers L) L)
    {w w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)} (h : σ • w = w') :
    ((M4aHerbrand.GenuineDescent.genuineDescentDatum K L).act σ x).2 w'
      = NumberField.PlaceTransport.transport σ h (x.2 w) := by p2m_exact_reverting @_root_.P2MW.S_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_snd_apply.solution

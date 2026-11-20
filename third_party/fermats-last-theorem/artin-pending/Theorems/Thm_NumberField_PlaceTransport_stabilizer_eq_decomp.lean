import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceTransport
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_PlaceTransport_stabilizer_eq_decomp

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_PlaceTransport_stabilizer_eq_decomp.lean` (source SHA-256 `fc7a8da917ba71b7b64c38890fc2f8d9f84a1cf2612631ac5fe5eaf131ca039e`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open scoped NumberField.PlaceTransport
theorem NumberField.PlaceTransport.stabilizer_eq_decomp (E K : Type*) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    MulAction.stabilizer (K ≃ₐ[E] K) w = NumberField.PlaceDecomp.decomp E K w := by p2m_exact_reverting @_root_.P2MW.S_NumberField_PlaceTransport_stabilizer_eq_decomp.solution

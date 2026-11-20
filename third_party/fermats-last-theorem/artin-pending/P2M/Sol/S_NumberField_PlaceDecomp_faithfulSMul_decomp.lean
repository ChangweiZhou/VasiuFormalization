import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.Artin.Theorems.Thm_NumberField_PlaceDecomp_smul_algebraMap
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceDecomp_faithfulSMul_decomp.lean` (source SHA-256 `dd5e1955256d8368fd749ff11758774f08a4556b8c98de74fa613f5d13762993`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceDecomp_faithfulSMul_decomp

set_option autoImplicit false
open scoped NumberField.PlaceDecomp

theorem solution (E K : Type) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    FaithfulSMul (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K) := by
  refine ⟨fun {σ τ} h => Subtype.ext (AlgEquiv.ext fun k => ?_)⟩
  apply (algebraMap K (w.adicCompletion K)).injective
  rw [← NumberField.PlaceDecomp.smul_algebraMap, ← NumberField.PlaceDecomp.smul_algebraMap]
  exact h _

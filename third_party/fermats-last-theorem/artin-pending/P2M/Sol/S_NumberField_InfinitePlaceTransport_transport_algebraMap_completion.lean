import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_InfinitePlaceTransport
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion.lean` (source SHA-256 `f845ce73ed44496ba387ac00a8aaa006fcec15c62015338087222a87bebafa5e`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion

set_option autoImplicit false
open scoped NumberField.LiesOver

theorem solution (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (v : NumberField.InfinitePlace K) {w w' : NumberField.InfinitePlace L}
    [w.1.LiesOver v.1] [w'.1.LiesOver v.1] (h : σ • w = w') (y : v.Completion) :
    NumberField.InfinitePlaceTransport.transport σ h (algebraMap v.Completion w.Completion y)
      = algebraMap v.Completion w'.Completion y := by

  have hc : ∀ (w₁ : NumberField.InfinitePlace L) [w₁.1.LiesOver v.1], Continuous (algebraMap v.Completion w₁.Completion) := by
    intro w₁ _
    have he : (algebraMap v.Completion w₁.Completion : v.Completion → w₁.Completion) = fun c => c • (1 : w₁.Completion) := by
      funext c; rw [Algebra.algebraMap_eq_smul_one]
    rw [he]; exact continuous_id.smul continuous_const
  refine NumberField.InfinitePlace.Completion.induction_on _ y
    (isClosed_eq ((NumberField.InfinitePlaceTransport.continuous_transport σ h).comp (hc w)) (hc w')) fun x => ?_

  change NumberField.InfinitePlaceTransport.transport σ h (algebraMap v.Completion w.Completion ((x : WithAbs v.1) : v.Completion))
    = algebraMap v.Completion w'.Completion ((x : WithAbs v.1) : v.Completion)
  rw [NumberField.InfinitePlace.Completion.algebraMap_coe, NumberField.InfinitePlace.Completion.algebraMap_coe,
    NumberField.InfinitePlaceTransport.transport_coe]
  congr 2
  change WithAbs.toAbs w'.1 (σ (algebraMap K L (WithAbs.ofAbs x))) = WithAbs.toAbs w'.1 (algebraMap K L (WithAbs.ofAbs x))
  rw [AlgEquiv.commutes]

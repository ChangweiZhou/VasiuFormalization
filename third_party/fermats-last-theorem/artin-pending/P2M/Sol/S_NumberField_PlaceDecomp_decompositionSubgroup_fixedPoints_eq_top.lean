import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceDecomp_decompositionSubgroup_fixedPoints_eq_top.lean` (source SHA-256 `261bc432219712e90fe7a09230d2eec5e150f7a8dbb32bc565c1dfb216e257dd`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceDecomp_decompositionSubgroup_fixedPoints_eq_top

set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped NumberField.PlaceDecomp Pointwise
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

theorem solution (E K : Type) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : HeightOneSpectrum (𝓞 K)) [Finite (NumberField.PlaceDecomp.decomp E K w)] :
    (w.adicCompletionIntegers K).decompositionSubgroup (FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  obtain ⟨σ, rfl⟩ := FixedPoints.toAlgAut_surjective (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K) f
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  show (MulSemiringAction.toAlgAut (NumberField.PlaceDecomp.decomp E K w)
      (FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)) (w.adicCompletion K) σ⁻¹) x ∈
    w.adicCompletionIntegers K ↔ x ∈ w.adicCompletionIntegers K
  rw [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply]
  exact NumberField.PlaceDecomp.smul_mem_adicCompletionIntegers_iff σ⁻¹ x

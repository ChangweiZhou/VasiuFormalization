import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.Artin.Theorems.Thm_NumberField_PlaceDecomp_faithfulSMul_decomp
import RequestProject.External.FLT.Artin.Theorems.Thm_NumberField_PlaceDecomp_decompositionSubgroup_fixedPoints_eq_top
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceDecomp_exists_mulEquiv_decompositionSubgroup_fixedPoints.lean` (source SHA-256 `8dba419b76ce670f5ef652ee556f54f9bc1791450665ff0059706092f8868feb`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceDecomp_exists_mulEquiv_decompositionSubgroup_fixedPoints

set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped NumberField.PlaceDecomp Pointwise
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

theorem solution (E K : Type) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : HeightOneSpectrum (𝓞 K)) [Finite (NumberField.PlaceDecomp.decomp E K w)] :
    ∃ Φ : NumberField.PlaceDecomp.decomp E K w ≃*
        ((w.adicCompletionIntegers K).decompositionSubgroup (FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K))),
      ∀ (σ : NumberField.PlaceDecomp.decomp E K w) (x : w.adicCompletion K),
        ((Φ σ : (w.adicCompletion K) ≃ₐ[FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)] (w.adicCompletion K)) : _) x = σ • x := by
  classical
  haveI := NumberField.PlaceDecomp.faithfulSMul_decomp E K w
  let Φ₁ := FixedPoints.toAlgAutMulEquiv (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)
  let Φ₂ : ((w.adicCompletion K) ≃ₐ[FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)] (w.adicCompletion K)) ≃*
      ((w.adicCompletionIntegers K).decompositionSubgroup (FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K))) :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr (NumberField.PlaceDecomp.decompositionSubgroup_fixedPoints_eq_top E K w).symm)
  refine ⟨Φ₁.trans Φ₂, fun σ x => ?_⟩
  show (MulSemiringAction.toAlgAut (NumberField.PlaceDecomp.decomp E K w)
      (FixedPoints.subfield (NumberField.PlaceDecomp.decomp E K w) (w.adicCompletion K)) (w.adicCompletion K) σ) x = σ • x
  rw [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply]

import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_PlaceDecompositionAction
import RequestProject.External.FLT.Artin.Theorems.Thm_NumberField_PlaceDecomp_smul_algebraMap
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one.lean` (source SHA-256 `2daf0d7d22eeb656ba40757b502463afa1d201ffe6b5649b217eb4017599b801`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_PlaceDecomp_decomp_eq_one_of_ramificationIdx_eq_one

set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped NumberField.PlaceDecomp
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000

theorem solution (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] [IsGalois E K] (w : HeightOneSpectrum (𝓞 K))
    (hw : (w.under (𝓞 E)).asIdeal.ramificationIdx' w.asIdeal = 1)
    (σ : NumberField.PlaceDecomp.decomp E K w)
    (hσ : ∀ a : w.adicCompletionIntegers K, σ • a - a ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers K)) :
    σ = 1 := by
  classical

  have hmem : (σ : K ≃ₐ[E] K) ∈ Ideal.inertia (K ≃ₐ[E] K) w.asIdeal := by
    refine AddSubgroup.mem_inertia.2 fun x => ?_
    show (σ : K ≃ₐ[E] K) • x - x ∈ w.asIdeal
    set a : w.adicCompletionIntegers K := algebraMap (𝓞 K) (w.adicCompletionIntegers K) x with ha
    have h1 := hσ a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at h1
    have h2 : Valued.v ((σ • a - a : w.adicCompletionIntegers K) : w.adicCompletion K) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).1 (σ • a - a).2
    have h3 : Valued.v ((σ • a - a : w.adicCompletionIntegers K) : w.adicCompletion K) < 1 := lt_of_le_of_ne h2 h1
    have hT : ∀ k : K, (((WithVal.equiv (w.valuation K)).symm k : WithVal (w.valuation K)) : w.adicCompletion K)
        = algebraMap K (w.adicCompletion K) k := fun k => by
      rw [HeightOneSpectrum.algebraMap_adicCompletion (𝓞 K) K w (S := K)]; rfl
    have key : ((σ • a - a : w.adicCompletionIntegers K) : w.adicCompletion K)
        = (((WithVal.equiv (w.valuation K)).symm (algebraMap (𝓞 K) K ((σ : K ≃ₐ[E] K) • x - x)) : WithVal (w.valuation K)) : w.adicCompletion K) := by
      rw [AddSubgroupClass.coe_sub, NumberField.PlaceDecomp.coe_smul_integers, ha,
        HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply, hT, hT, NumberField.PlaceDecomp.smul_algebraMap, ← map_sub]
      congr 1
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem w (K := K), ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← key]
    exact h3

  have hcard : Nat.card (Ideal.inertia (K ≃ₐ[E] K) w.asIdeal) = 1 := by
    haveI : w.asIdeal.LiesOver (w.under (𝓞 E)).asIdeal := by rw [HeightOneSpectrum.under_asIdeal]; infer_instance
    haveI := (w.under (𝓞 E)).isMaximal
    haveI := w.isMaximal

    have hsep : Algebra.IsSeparable (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal) (𝓞 K ⧸ w.asIdeal) := by
      letI := Ideal.Quotient.field (w.under (𝓞 E)).asIdeal
      letI := Ideal.Quotient.field w.asIdeal
      haveI : Finite (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (w.under (𝓞 E)).ne_bot
      haveI : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
      haveI : PerfectField (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal) := PerfectField.ofFinite
      exact Algebra.IsAlgebraic.isSeparable_of_perfectField
    haveI := hsep
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[E] K) (w.under (𝓞 E)).asIdeal w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (w.under (𝓞 E)).asIdeal w.asIdeal (K ≃ₐ[E] K),
      ← Ideal.ramificationIdx'_eq_ramificationIdx (p := (w.under (𝓞 E)).asIdeal) (q := w.asIdeal)
        (w.under (𝓞 E)).ne_bot, hw]

  have hbot : Ideal.inertia (K ≃ₐ[E] K) w.asIdeal = ⊥ := Subgroup.card_eq_one.1 hcard
  rw [hbot, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

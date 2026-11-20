import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.Artin.Theorems.Thm_HeckeCharacter_count_coe_fadContentHom
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap.lean` (source SHA-256 `58bb71050fa172f0914776e54524646653b39528510cbeb795f4794ec17c9098`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap

set_option autoImplicit false
open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

namespace AB1Aux

theorem eq_of_count_eq (K : Type*) [Field K] [NumberField K] {I J : FractionalIdeal ((𝓞 K)⁰) K}
    (hI : I ≠ 0) (hJ : J ≠ 0) (h : ∀ v : HeightOneSpectrum (𝓞 K), FractionalIdeal.count K v I = FractionalIdeal.count K v J) :
    I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => by rw [h v]

theorem count_spanSingleton (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {α : K} (hα : α ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) = -WithZero.log (v.valuation K α) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ α
  simp only at hα ⊢
  have hr : r ≠ 0 := by
    rintro rfl
    exact hα (IsLocalization.mk'_zero s)
  have hs : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hI : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K r s) ≠ 0 := by
    rw [FractionalIdeal.spanSingleton_ne_zero_iff]; exact hα
  have hfac : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K r s) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) s)⁻¹ * ((Ideal.span {r} : Ideal (𝓞 K)) : FractionalIdeal ((𝓞 K)⁰) K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      IsFractionRing.mk'_eq_div, div_eq_inv_mul]
  rw [FractionalIdeal.count_well_defined K v hI hfac, HeightOneSpectrum.valuation_of_mk',
    HeightOneSpectrum.intValuation_if_neg v hr, HeightOneSpectrum.intValuation_if_neg v hs,
    ← WithZero.exp_sub, WithZero.log_exp]
  ring

theorem placeOrd_principal (K : Type*) [Field K] [NumberField K] (α : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    placeOrd K (projFin K (Units.map (algebraMap K (AdeleRing (𝓞 K) K) : K →* AdeleRing (𝓞 K) K) α)) v =
      -WithZero.log (v.valuation K (α : K)) := by
  show -WithZero.log (Valued.v ((algebraMap K (FiniteAdeleRing (𝓞 K) K) (α : K)) v)) = _
  rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

end AB1Aux

theorem solution
    (K : Type*) [Field K] [NumberField K] (α : Kˣ) :
    ((fadContentHom K (projFin K (Units.map (algebraMap K (AdeleRing (𝓞 K) K) : K →* AdeleRing (𝓞 K) K) α)) :
        (FractionalIdeal ((𝓞 K)⁰) K)ˣ) : FractionalIdeal ((𝓞 K)⁰) K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) := by
  refine AB1Aux.eq_of_count_eq K (Units.ne_zero _)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero α)) fun v => ?_
  rw [HeckeCharacter.count_coe_fadContentHom, AB1Aux.count_spanSingleton K v (Units.ne_zero α),
    AB1Aux.placeOrd_principal]

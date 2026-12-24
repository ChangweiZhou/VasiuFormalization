/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_Valuation_eq_comap_of_valuationSubring_le_comap.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.KrullDimension.PID
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_Valuation_eq_comap_of_valuationSubring_le_comap

open scoped WithZero

namespace Valuation
p2m_export "Valuation" "valuationSubring ext mem_valuationSubring_iff comap_apply ne_zero_iff IsNontrivial comap IsEquiv isEquiv_iff_valuationSubring"
p2m_open "Valuation"

variable {L : Type*} [Field L]

theorem eq_of_valuationSubring_eq_aux (v w : Valuation L ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (h : v.valuationSubring = w.valuationSubring) : v = w := by
  have heq : v.IsEquiv w := (Valuation.isEquiv_iff_valuationSubring _ _).mpr h

  obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1))
  obtain ⟨ρ, hρ⟩ := hw (WithZero.exp (-1))
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, map_zero] at hρ; exact WithZero.exp_ne_zero hρ.symm

  have hwπ : w π = WithZero.exp (-1) := by
    have hwπ1 : w π < 1 := heq.lt_one_iff_lt_one.mp (by rw [hπ]; decide)
    have hwπ0 : w π ≠ 0 := (w.ne_zero_iff).mpr hπ0

    have hle : w π ≤ w ρ := by
      rw [hρ, ← WithZero.exp_log hwπ0, WithZero.exp_le_exp]
      have : WithZero.log (w π) < 0 := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hwπ0]; exact hwπ1
      omega

    have hvle : v π ≤ v ρ := (heq π ρ).mpr hle
    have hvρ1 : v ρ < 1 := heq.lt_one_iff_lt_one.mpr (by rw [hρ]; decide)
    have hvρ0 : v ρ ≠ 0 := (v.ne_zero_iff).mpr hρ0
    have hvρ : v ρ = v π := by
      rw [hπ] at hvle ⊢
      rw [← WithZero.exp_log hvρ0, WithZero.exp_le_exp] at hvle
      rw [← WithZero.exp_log hvρ0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvρ1
      rw [← WithZero.exp_log hvρ0, WithZero.exp_inj]
      omega
    rw [← hρ]
    exact ((Valuation.IsEquiv.eq_iff heq).mp hvρ).symm

  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hvx0 : v x ≠ 0 := (v.ne_zero_iff).mpr hx
  set k := WithZero.log (v x) with hk
  have hvx : v x = v (π ^ (-k)) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, neg_neg, hk,
      WithZero.exp_log hvx0]
  have hwx : w x = w (π ^ (-k)) := (Valuation.IsEquiv.eq_iff heq).mp hvx
  rw [hwx, map_zpow₀, hwπ, hvx, map_zpow₀, hπ]

/-- [port] Replaces the newer-Mathlib `ValuationSubring.eq_of_le_of_ne_top` at its single use:
a proper valuation subring containing the valuation ring of a `ℤᵐ⁰`-valuation equals it. -/
theorem eq_valuationSubring_of_le_of_ne_top_aux (w : Valuation L ℤᵐ⁰) (B : ValuationSubring L)
    (hle : w.valuationSubring ≤ B) (hne : B ≠ ⊤) : w.valuationSubring = B := by
  refine le_antisymm hle fun x hxB => ?_
  rw [mem_valuationSubring_iff]
  by_contra hx
  push_neg at hx
  apply hne
  rw [eq_top_iff]
  intro z _
  have hx0 : w x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hlog : 0 < WithZero.log (w x) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hx0, WithZero.exp_zero]; exact hx
  have hxne : x ≠ 0 := (w.ne_zero_iff).mp hx0
  by_cases hz : w z = 0
  · rw [(w.zero_iff).mp hz]; exact B.zero_mem
  set N : ℕ := (WithZero.log (w z)).toNat
  have hzN : w z ≤ w x ^ N := by
    rw [← WithZero.exp_log hz, ← WithZero.exp_log hx0, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
      nsmul_eq_mul]
    have h1 : WithZero.log (w z) ≤ (N : ℤ) := Int.self_le_toNat _
    have h2 : (N : ℤ) ≤ N * WithZero.log (w x) := by
      have : (1 : ℤ) ≤ WithZero.log (w x) := hlog
      nlinarith [Int.natCast_nonneg N]
    exact h1.trans h2
  have hxN : x ^ N ∈ B := B.pow_mem hxB N
  have hq : z * (x ^ N)⁻¹ ∈ B := by
    apply hle
    rw [mem_valuationSubring_iff, map_mul, map_inv₀, map_pow]
    have hpos : w x ^ N ≠ 0 := pow_ne_zero _ hx0
    rw [mul_inv_le_iff₀ (zero_lt_iff.mpr hpos), one_mul]
    exact hzN
  have : z = z * (x ^ N)⁻¹ * x ^ N := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hxne), mul_one]
  rw [this]
  exact B.mul_mem _ _ hq hxN

lemma valuationSubring_comap {L' : Type*} [Field L'] (v : Valuation L' ℤᵐ⁰) (σ : L →+* L') :
    (v.comap σ).valuationSubring = v.valuationSubring.comap σ := by
  ext x
  rw [mem_valuationSubring_iff, ValuationSubring.mem_comap, mem_valuationSubring_iff, comap_apply]

theorem eq_comap_of_valuationSubring_le_comap_aux {L' : Type*} [Field L'] {v : Valuation L' ℤᵐ⁰}
    {w : Valuation L ℤᵐ⁰} (hv : Function.Surjective v) (hw : Function.Surjective w) (σ : L ≃+* L')
    (hle : w.valuationSubring ≤ v.valuationSubring.comap σ.toRingHom) : w = v.comap σ.toRingHom := by
  have hvσ : Function.Surjective (v.comap σ.toRingHom) := fun γ => by
    obtain ⟨y, hy⟩ := hv γ
    exact ⟨σ.symm y, by rw [comap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, hy]⟩
  haveI : w.IsNontrivial := by
    obtain ⟨π, hπ⟩ := hw (WithZero.exp (-1))
    exact ⟨π, by rw [hπ]; exact ⟨WithZero.exp_ne_zero, by decide⟩⟩
  have hne : (v.comap σ.toRingHom).valuationSubring ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hvσ (WithZero.exp 1)
    intro h
    have hx' : x ∈ (v.comap σ.toRingHom).valuationSubring := h ▸ ValuationSubring.mem_top x
    rw [mem_valuationSubring_iff, hx] at hx'
    exact absurd hx' (by decide)
  rw [← valuationSubring_comap] at hle
  exact eq_of_valuationSubring_eq_aux w _ hw hvσ (eq_valuationSubring_of_le_of_ne_top_aux w _ hle hne)

end Valuation

theorem solution {L L' : Type*} [Field L] [Field L'] {v : Valuation L' (WithZero (Multiplicative ℤ))} {w : Valuation L (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v) (hw : Function.Surjective w) (σ : L ≃+* L') (hle : w.valuationSubring ≤ v.valuationSubring.comap σ.toRingHom) : w = v.comap σ.toRingHom :=
  Valuation.eq_comap_of_valuationSubring_le_comap_aux hv hw σ hle

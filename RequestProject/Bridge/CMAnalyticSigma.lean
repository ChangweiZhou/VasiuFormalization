import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From `μ ∘ σ = β` on torsion to `σ = m⁻¹ β` (CM-4e (c)-(d), analytic side)

Let `Λ, Λ'` be subgroups of `ℂ`, `μ : ℂ/Λ' → ℂ/Λ` multiplication by `m ≠ 0` with `m Λ' ⊆ Λ`, and
`d Λ ⊆ m Λ'`. If an additive map `s : ℂ/Λ → ℂ/Λ'` satisfies `μ (s z) = β z` on the points of order
prime to `p`, where `d` is prime to `p`, then `m⁻¹ β Λ ⊆ Λ'` and `s z = m⁻¹ β z` on those points.
The proof writes `z = d w` (the order of `w` is still prime to `p`).
-/

namespace VasiuICM.TauCetiBridge.AnalyticSigma

open QuotientAddGroup

variable (Λ Λ' : AddSubgroup ℂ) {m : ℂ} (hm : m ≠ 0) (hmΛ : ∀ x ∈ Λ', m * x ∈ Λ)

/-- Multiplication by `m`, as a map `ℂ/Λ' → ℂ/Λ`. -/
noncomputable def mulMap : ℂ ⧸ Λ' →+ ℂ ⧸ Λ :=
  QuotientAddGroup.map Λ' Λ (AddMonoidHom.mulLeft m) fun x hx ↦ hmΛ x hx

include hm in
theorem sigma_eq_of_mu {β : ℂ} {d p : ℕ} (hd0 : d ≠ 0) (hdp : d.Coprime p)
    (hdΛ : ∀ x ∈ Λ, ∃ y ∈ Λ', (d : ℂ) * x = m * y) (s : ℂ ⧸ Λ →+ ℂ ⧸ Λ')
    (hs : ∀ (z : ℂ) (n : ℕ), n.Coprime p → (n : ℂ) * z ∈ Λ →
      mulMap Λ Λ' hmΛ (s (z : ℂ ⧸ Λ)) = ((β * z : ℂ) : ℂ ⧸ Λ)) :
    (∀ x ∈ Λ, m⁻¹ * β * x ∈ Λ') ∧
      ∀ (z : ℂ) (n : ℕ), n.Coprime p → (n : ℂ) * z ∈ Λ →
        s (z : ℂ ⧸ Λ) = ((m⁻¹ * β * z : ℂ) : ℂ ⧸ Λ') := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd0
  have key : ∀ (z : ℂ) (n : ℕ), n.Coprime p → (n : ℂ) * z ∈ Λ →
      s (z : ℂ ⧸ Λ) = ((m⁻¹ * β * z : ℂ) : ℂ ⧸ Λ') := by
    intro z n hn hz
    obtain ⟨w, rfl⟩ : ∃ w, z = d * w := ⟨z / d, by field_simp⟩
    have hw : ((n * d : ℕ) : ℂ) * w ∈ Λ := by
      have : ((n * d : ℕ) : ℂ) * w = (n : ℂ) * (d * w) := by rw [Nat.cast_mul]; ring
      rw [this]; exact hz
    have h1 := hs w (n * d) (Nat.Coprime.mul_left hn hdp) hw
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (s (w : ℂ ⧸ Λ))
    rw [← ht] at h1
    have h2 : m * t - β * w ∈ Λ := by
      have h1' : ((m * t : ℂ) : ℂ ⧸ Λ) = ((β * w : ℂ) : ℂ ⧸ Λ) := h1
      exact (QuotientAddGroup.eq_iff_sub_mem).1 h1'
    obtain ⟨y, hy, hdy⟩ := hdΛ _ h2
    have hzw : ((d * w : ℂ) : ℂ ⧸ Λ) = d • (w : ℂ ⧸ Λ) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hzw, map_nsmul, ← ht, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
    have : d • t - m⁻¹ * β * (d * w) = y := by
      rw [nsmul_eq_mul]
      apply mul_left_cancel₀ hm
      rw [← hdy]
      field_simp
    rw [this]; exact hy
  refine ⟨fun x hx ↦ ?_, key⟩
  have h := key x 1 (Nat.coprime_one_left p) (by simpa using hx)
  rw [(QuotientAddGroup.eq_zero_iff x).2 hx, map_zero] at h
  exact (QuotientAddGroup.eq_zero_iff _).1 h.symm

include hm in
/-- **Level form**: `μ (s z) = β z` on the points of level `N d` gives `s z = m⁻¹ β z` on the
points of level `N`, and `m⁻¹ β Λ ⊆ Λ'`. -/
theorem sigma_eq_of_mu_level {β : ℂ} {d : ℕ} (hd0 : d ≠ 0) (N : ℕ)
    (hdΛ : ∀ x ∈ Λ, ∃ y ∈ Λ', (d : ℂ) * x = m * y) (s : ℂ ⧸ Λ →+ ℂ ⧸ Λ')
    (hs : ∀ z : ℂ, ((N * d : ℕ) : ℂ) * z ∈ Λ →
      mulMap Λ Λ' hmΛ (s (z : ℂ ⧸ Λ)) = ((β * z : ℂ) : ℂ ⧸ Λ)) :
    (∀ x ∈ Λ, m⁻¹ * β * x ∈ Λ') ∧
      ∀ z : ℂ, (N : ℂ) * z ∈ Λ → s (z : ℂ ⧸ Λ) = ((m⁻¹ * β * z : ℂ) : ℂ ⧸ Λ') := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd0
  have key : ∀ z : ℂ, (N : ℂ) * z ∈ Λ → s (z : ℂ ⧸ Λ) = ((m⁻¹ * β * z : ℂ) : ℂ ⧸ Λ') := by
    intro z hz
    obtain ⟨w, rfl⟩ : ∃ w, z = d * w := ⟨z / d, by field_simp⟩
    have hw : ((N * d : ℕ) : ℂ) * w ∈ Λ := by
      have : ((N * d : ℕ) : ℂ) * w = (N : ℂ) * (d * w) := by rw [Nat.cast_mul]; ring
      rw [this]; exact hz
    have h1 := hs w hw
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (s (w : ℂ ⧸ Λ))
    rw [← ht] at h1
    have h2 : m * t - β * w ∈ Λ := by
      have h1' : ((m * t : ℂ) : ℂ ⧸ Λ) = ((β * w : ℂ) : ℂ ⧸ Λ) := h1
      exact (QuotientAddGroup.eq_iff_sub_mem).1 h1'
    obtain ⟨y, hy, hdy⟩ := hdΛ _ h2
    have hzw : ((d * w : ℂ) : ℂ ⧸ Λ) = d • (w : ℂ ⧸ Λ) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hzw, map_nsmul, ← ht, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
    have : d • t - m⁻¹ * β * (d * w) = y := by
      rw [nsmul_eq_mul]
      apply mul_left_cancel₀ hm
      rw [← hdy]
      field_simp
    rw [this]; exact hy
  refine ⟨fun x hx ↦ ?_, key⟩
  have h := key x (by simpa [nsmul_eq_mul] using Λ.nsmul_mem hx N)
  rw [(QuotientAddGroup.eq_zero_iff x).2 hx, map_zero] at h
  exact (QuotientAddGroup.eq_zero_iff _).1 h.symm

end VasiuICM.TauCetiBridge.AnalyticSigma

import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The lattice of `σE` is `𝔭⁻¹ Λ` (CM-4e (e), lattice side)

Let `θ` with `θ² - bθ + c = 0` stabilise subgroups `Λ, Λ'` of `ℂ`, `p` a prime with `r` a simple root
of `X² - bX + c` mod `p` (the degree-one prime `𝔭 = (p, θ - r)`), `β = a + e θ` with
`p ∣ a + e r` (`β ∈ 𝔭`) and `N(β) = p d`, `p ∤ d`. Let `m ≠ 0` with `m Λ' ⊆ Λ ⊇ ... ⊇ d Λ ⊆ m Λ'`,
and `γ = m⁻¹ β` with `γ Λ ⊆ Λ'`, injective on prime-to-`p` torsion. Then
`γ z ∈ Λ' ↔ p z ∈ Λ ∧ (θ - r) z ∈ Λ`, i.e. `γ⁻¹ Λ' = 𝔭⁻¹ Λ`.
-/

namespace VasiuICM.TauCetiBridge.LatticePrime

variable {Λ : AddSubgroup ℂ} {θ : ℂ}

theorem intMul_mem (k : ℤ) {x : ℂ} (hx : x ∈ Λ) : (k : ℂ) * x ∈ Λ := by
  rw [← zsmul_eq_mul]; exact Λ.zsmul_mem hx k

theorem lin_mem (hθ : ∀ x ∈ Λ, θ * x ∈ Λ) (k l : ℤ) {x : ℂ} (hx : x ∈ Λ) :
    ((k : ℂ) + l * θ) * x ∈ Λ := by
  rw [add_mul, mul_assoc]
  exact Λ.add_mem (intMul_mem k hx) (intMul_mem l (hθ x hx))

/-- An integer prime to `p` has an inverse mod `p`. -/
theorem exists_inv_mod {p : ℕ} (hp : p.Prime) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' k : ℤ, e' * e = 1 + p * k := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hcop : IsCoprime e (p : ℤ) :=
    (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 he |>.symm
  obtain ⟨u, v, huv⟩ := hcop
  exact ⟨u, -v, by linear_combination huv⟩

theorem not_dvd_e {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {a b c e r : ℤ}
    (hN : a ^ 2 + a * b * e + c * e ^ 2 = p * d) (hβ : (p : ℤ) ∣ a + e * r) :
    ¬ (p : ℤ) ∣ e := by
  intro he
  have ha : (p : ℤ) ∣ a := by
    have := dvd_sub hβ (dvd_mul_of_dvd_left he r); simpa using this
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨e', rfl⟩ := he
  have : (p : ℤ) * (p * (a' ^ 2 + a' * b * e' + c * e' ^ 2)) = p * d := by rw [← hN]; ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : (p : ℤ) ∣ d := ⟨_, (mul_left_cancel₀ hp0 this).symm⟩
  exact hpd (Int.natCast_dvd_natCast.1 h2)

variable {Λ' : AddSubgroup ℂ}

theorem lattice_eq_inv_prime {b c : ℤ} (hθq : θ ^ 2 - b * θ + c = 0)
    (hθ : ∀ x ∈ Λ, θ * x ∈ Λ) {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {r : ℤ} (hsimple : ¬ (p : ℤ) ∣ 2 * r - b) {a e : ℤ}
    (hN : a ^ 2 + a * b * e + c * e ^ 2 = p * d) (hβ : (p : ℤ) ∣ a + e * r)
    {m : ℂ} (hm : m ≠ 0) (hmΛ : ∀ x ∈ Λ', m * x ∈ Λ)
    (hdΛ : ∀ x ∈ Λ, ∃ y ∈ Λ', (d : ℂ) * x = m * y)
    (hγΛ : ∀ x ∈ Λ, m⁻¹ * (a + e * θ) * x ∈ Λ')
    (hinj : ∀ (z : ℂ) (n : ℕ), n.Coprime p → (n : ℂ) * z ∈ Λ →
      m⁻¹ * (a + e * θ) * z ∈ Λ' → z ∈ Λ) (z : ℂ) :
    m⁻¹ * (a + e * θ) * z ∈ Λ' ↔ (p : ℂ) * z ∈ Λ ∧ (θ - r) * z ∈ Λ := by
  set β : ℂ := a + e * θ with hβdef
  set βbar : ℂ := (a + e * b : ℤ) - e * θ with hβbar
  have hnorm : βbar * β = (p * d : ℕ) := by
    have hN' : (a : ℂ) ^ 2 + a * b * e + c * e ^ 2 = p * d := by exact_mod_cast hN
    rw [hβbar, hβdef]; push_cast
    linear_combination (-(e : ℂ) ^ 2) * hθq + hN'
  have hβbarΛ : ∀ x ∈ Λ, βbar * x ∈ Λ := fun x hx ↦ by
    have := lin_mem hθ (a + e * b) (-e) hx
    convert this using 2; rw [hβbar]; push_cast; ring
  have he := not_dvd_e hp hpd hN hβ
  constructor
  · intro hz
    have hβz : β * z ∈ Λ := by
      have := hmΛ _ hz
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hm, one_mul] at this
    -- `p z ∈ Λ`: `d (p z) = βbar (β z) ∈ Λ` and `p z` is in `γ⁻¹ Λ'`
    have hpz : (p : ℂ) * z ∈ Λ := by
      refine hinj _ d ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd))) ?_ ?_
      · have := hβbarΛ _ hβz
        rw [← mul_assoc, hnorm] at this; push_cast at this
        convert this using 1; ring
      · have := Λ'.zsmul_mem hz p
        rw [zsmul_eq_mul] at this; push_cast at this
        convert this using 1; ring
    refine ⟨hpz, ?_⟩
    obtain ⟨e', k, hk⟩ := exists_inv_mod hp he
    -- `e' β - (θ - r) = p (s + k θ)` with `s` an integer
    obtain ⟨s, hs⟩ : (p : ℤ) ∣ e' * a + r := by
      have h1 : e' * a + r = e' * (a + e * r) - r * (e' * e - 1) := by ring
      rw [h1, hk]
      exact dvd_sub (dvd_mul_of_dvd_right hβ _) (dvd_mul_of_dvd_right (by simp) _)
    have hid : (θ - r) * z = (e' : ℂ) * (β * z) - ((s : ℂ) + k * θ) * ((p : ℂ) * z) := by
      have hk' : (e' : ℂ) * e = 1 + p * k := by exact_mod_cast hk
      have hs' : (e' : ℂ) * a + r = p * s := by exact_mod_cast hs
      rw [hβdef]
      linear_combination (-(θ * z)) * hk' + (-z) * hs'
    rw [hid]
    exact Λ.sub_mem (intMul_mem e' hβz) (lin_mem hθ s k hpz)
  · rintro ⟨hpz, hθz⟩
    -- `(βbar / p) Λ ⊆ γ⁻¹ Λ'`
    have hbarmem : ∀ x ∈ Λ, m⁻¹ * β * (βbar * x / p) ∈ Λ' := fun x hx ↦ by
      obtain ⟨y, hy, hdy⟩ := hdΛ x hx
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : m⁻¹ * β * (βbar * x / p) = y := by
        have h1 : m⁻¹ * β * (βbar * x / p) = m⁻¹ * ((βbar * β) * x) / p := by ring
        rw [h1, hnorm]; push_cast
        rw [mul_assoc (p : ℂ), hdy]
        field_simp
      rw [this]; exact hy
    have hu : ¬ (p : ℤ) ∣ e * (b - 2 * r) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      intro h
      rcases hpz.dvd_or_dvd h with h | h
      · exact he h
      · exact hsimple (by have := dvd_neg.2 h; convert this using 1; ring)
    obtain ⟨u', k1, hk1⟩ := exists_inv_mod hp hu
    obtain ⟨s0, hs0⟩ := hβ
    have hdecomp : z = βbar * ((u' : ℂ) * ((p : ℂ) * z)) / p -
        ((u' * s0 + k1 : ℤ) : ℂ) * ((p : ℂ) * z) + ((u' * e : ℤ) : ℂ) * ((θ - r) * z) := by
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hk1' : (u' : ℂ) * (e * (b - 2 * r)) = 1 + p * k1 := by exact_mod_cast hk1
      have hs0' : (a : ℂ) + e * r = p * s0 := by exact_mod_cast hs0
      have hcancel : βbar * ((u' : ℂ) * ((p : ℂ) * z)) / p = βbar * u' * z := by
        field_simp
      rw [hcancel, hβbar]; push_cast
      linear_combination (-z) * hk1' + (-(u' : ℂ) * z) * hs0'
    have hsplit : m⁻¹ * β * z = m⁻¹ * β * (βbar * ((u' : ℂ) * ((p : ℂ) * z)) / p) -
        m⁻¹ * β * (((u' * s0 + k1 : ℤ) : ℂ) * ((p : ℂ) * z)) +
        m⁻¹ * β * (((u' * e : ℤ) : ℂ) * ((θ - r) * z)) := by
      conv_lhs => rw [hdecomp]
      ring
    rw [hsplit]
    exact Λ'.add_mem (Λ'.sub_mem (hbarmem _ (intMul_mem u' hpz)) (hγΛ _ (intMul_mem _ hpz)))
      (hγΛ _ (intMul_mem _ hθz))

end VasiuICM.TauCetiBridge.LatticePrime

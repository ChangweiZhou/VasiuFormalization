import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Integral factorial-unit binomial identities

This file formalizes the coefficient algebra used in the truncated-exponential
step of Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`.  No rational algebra is assumed:
all denominators are inverses of explicitly supplied factorial units.
-/

namespace VasiuICM

variable {R : Type*} [CommRing R] {p : ℕ}

/-- **Factorial inverse coefficient in Proposition `prop:lie-recovery`, §3.2.**
For `i < p`, this is the inverse of the canonical unit whose value is `i!` in
`R`; thus the coefficient is chosen canonically from the supplied `IsUnit`
witness, rather than as an arbitrary inverse. -/
noncomputable def factorialInverseCoefficient
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (i : Fin p) : R :=
  ↑((hfac i i.isLt).unit⁻¹)

/-- **Integral-unit coefficient in Proposition `prop:lie-recovery`, §3.2.**
Every canonical inverse-factorial coefficient is itself a unit of the base ring. -/
theorem factorialInverseCoefficient_isUnit
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (i : Fin p) :
    IsUnit (factorialInverseCoefficient hfac i) := by
  unfold factorialInverseCoefficient
  exact Units.isUnit _

/-- **Factorial cancellation used in Proposition `prop:lie-recovery`, §3.2.**
The canonical coefficient `(i!)⁻¹` multiplied by `i!` is one. -/
@[simp] theorem factorialInverseCoefficient_mul_factorial
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (i : Fin p) :
    factorialInverseCoefficient hfac i * (i.val.factorial : R) = 1 := by
  unfold factorialInverseCoefficient
  simp

/-- **Factorial cancellation used in Proposition `prop:lie-recovery`, §3.2.**
Multiplication in the opposite order also gives one. -/
@[simp] theorem factorial_mul_factorialInverseCoefficient
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) (i : Fin p) :
    (i.val.factorial : R) * factorialInverseCoefficient hfac i = 1 := by
  rw [mul_comm, factorialInverseCoefficient_mul_factorial]

/-- **Constant coefficient in the truncated exponential of Proposition
`prop:lie-recovery`, §3.2.**  The inverse coefficient of `0!` is one. -/
@[simp] theorem factorialInverseCoefficient_zero
    (hp : 0 < p) (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    factorialInverseCoefficient hfac ⟨0, hp⟩ = 1 := by
  unfold factorialInverseCoefficient
  simp [Nat.factorial]

/-- **Linear coefficient in the truncated exponential of Proposition
`prop:lie-recovery`, §3.2.**  The inverse coefficient of `1!` is one. -/
@[simp] theorem factorialInverseCoefficient_one
    (hp : 1 < p) (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    factorialInverseCoefficient hfac ⟨1, hp⟩ = 1 := by
  simp [factorialInverseCoefficient, Nat.factorial_one]

/-- **Integral binomial convolution behind Proposition `prop:lie-recovery`,
§3.2.**  For `n < p`, the sum of the products of canonical factorial-unit
coefficients, weighted by `s^i t^j`, is the coefficient of `(s+t)^n`.
This is the division-free form of
`Σ_{i+j=n} s^i t^j/(i!j!) = (s+t)^n/n!`. -/
theorem truncatedExp_coefficient_convolution
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    {n : ℕ} (hn : n < p) (s t : R) :
    ∑ ij : (Finset.antidiagonal n),
      (factorialInverseCoefficient hfac ⟨ij.1.1, lt_of_le_of_lt
          (Finset.HasAntidiagonal.antidiagonal.fst_le ij.2) hn⟩ * s ^ ij.1.1) *
        (factorialInverseCoefficient hfac ⟨ij.1.2, lt_of_le_of_lt
          (Finset.HasAntidiagonal.antidiagonal.snd_le ij.2) hn⟩ * t ^ ij.1.2) =
      factorialInverseCoefficient hfac ⟨n, hn⟩ * (s + t) ^ n := by
  rw [add_pow]
  rw [Finset.mul_sum]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  symm
  rw [← Finset.sum_coe_sort]
  -- Key identity: factorialInverseCoefficient hfac ⟨n, hn⟩ * n.choose i = 
  --   factorialInverseCoefficient hfac ⟨i, hi⟩ * factorialInverseCoefficient hfac ⟨n-i, hni⟩
  have hi_bound : ∀ i, i < n + 1 → i < p := fun i hi => by omega
  have hni_bound : ∀ i, i < n + 1 → n - i < p := fun i hi => by
    have : n - i ≤ n := Nat.sub_le n i
    omega
  have key : ∀ (i : ℕ) (hi : i < n + 1),
    factorialInverseCoefficient hfac ⟨n, hn⟩ * ↑(Nat.choose n i) =
    factorialInverseCoefficient hfac ⟨i, hi_bound i hi⟩ * factorialInverseCoefficient hfac ⟨n - i, hni_bound i hi⟩ := by
    intro i hi
    -- Define the units first
    let hfac_n := (hfac n hn).unit
    let hfac_i := (hfac i (hi_bound i hi)).unit
    let hfac_ni := (hfac (n - i) (hni_bound i hi)).unit
    have eq_u : factorialInverseCoefficient hfac ⟨n, hn⟩ = ↑hfac_n⁻¹ := rfl
    have eq_vi : factorialInverseCoefficient hfac ⟨i, hi_bound i hi⟩ = ↑hfac_i⁻¹ := rfl
    have eq_vni : factorialInverseCoefficient hfac ⟨n - i, hni_bound i hi⟩ = ↑hfac_ni⁻¹ := rfl
    rw [eq_u, eq_vi, eq_vni]
    -- The key identity: n.choose i * i! * (n-i)! = n!
    have choose_fact : Nat.choose n i * i.factorial * (n - i).factorial = n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hi)]
    -- In the ring: (n.choose i : R) * hfac_i * hfac_ni = hfac_n
    have hu : (hfac_n : R) = (n.factorial : R) := (hfac n hn).unit_spec
    have hvi : (hfac_i : R) = (i.factorial : R) := (hfac i (hi_bound i hi)).unit_spec
    have hvni : (hfac_ni : R) = ((n - i).factorial : R) := (hfac (n - i) (hni_bound i hi)).unit_spec
    -- From choose_fact: (n.choose i) * i! * (n-i)! = n!
    -- So in R: (n.choose i : R) * hfac_i * hfac_ni = hfac_n
    have key_eq : (Nat.choose n i : R) * hfac_i * hfac_ni = hfac_n := by
      calc (Nat.choose n i : R) * hfac_i * hfac_ni
          = (Nat.choose n i : R) * (hfac_i : R) * (hfac_ni : R) := by ring
        _ = (Nat.choose n i : R) * (i.factorial : R) * ((n - i).factorial : R) := by rw [hvi, hvni]
        _ = (n.factorial : R) := by
            rw [← Nat.cast_mul, ← Nat.cast_mul, choose_fact]
        _ = hfac_n := hu.symm
    -- From key_eq: hfac_n⁻¹ * (n.choose i) = hfac_i⁻¹ * hfac_ni⁻¹
    -- hfac_n⁻¹ * (n.choose i) * hfac_i * hfac_ni = 1
    have h1 : ↑(hfac_n⁻¹) * (Nat.choose n i : R) * hfac_i * hfac_ni = 1 := by
      calc ↑(hfac_n⁻¹) * (Nat.choose n i : R) * hfac_i * hfac_ni
          = ↑(hfac_n⁻¹) * ((Nat.choose n i : R) * hfac_i * hfac_ni) := by ring
        _ = ↑(hfac_n⁻¹) * hfac_n := by rw [key_eq]
        _ = 1 := Units.inv_mul hfac_n
    -- Since hfac_i * hfac_ni is a unit and hfac_n⁻¹ * (n.choose i) * (hfac_i * hfac_ni) = 1,
    -- we have hfac_n⁻¹ * (n.choose i) = (hfac_i * hfac_ni)⁻¹ = hfac_i⁻¹ * hfac_ni⁻¹
    have h1' : (↑hfac_n⁻¹ * (Nat.choose n i : R)) * ↑(hfac_i * hfac_ni) = 1 := by
      rw [Units.val_mul]; ring_nf at h1 ⊢; exact h1
    -- Multiply both sides of h1' by (hfac_i * hfac_ni)⁻¹ on the right
    have h2 : ↑hfac_n⁻¹ * (Nat.choose n i : R) = ↑((hfac_i * hfac_ni)⁻¹) := by
      have hinv_mul : (↑((hfac_i * hfac_ni)⁻¹) : R) * ↑(hfac_i * hfac_ni) = 1 := Units.inv_mul (hfac_i * hfac_ni)
      calc ↑hfac_n⁻¹ * (Nat.choose n i : R)
          = ↑hfac_n⁻¹ * (Nat.choose n i : R) * 1 := by rw [mul_one]
        _ = ↑hfac_n⁻¹ * (Nat.choose n i : R) * (↑((hfac_i * hfac_ni)⁻¹) * ↑(hfac_i * hfac_ni)) := by rw [hinv_mul]
        _ = (↑hfac_n⁻¹ * (Nat.choose n i : R) * ↑(hfac_i * hfac_ni)) * ↑((hfac_i * hfac_ni)⁻¹) := by ring
        _ = 1 * ↑((hfac_i * hfac_ni)⁻¹) := by rw [h1']
        _ = ↑((hfac_i * hfac_ni)⁻¹) := by rw [one_mul]
    rw [h2]
    have step : ((hfac_i * hfac_ni)⁻¹ : Rˣ) = hfac_ni⁻¹ * hfac_i⁻¹ := by
      ext; simp
    rw [step, Units.val_mul]; ring
  -- Both sums are over Finset.antidiagonal n (after sum_coe_sort)
  -- Use the bijection to align the sums
  apply Finset.sum_bij (fun a _ => ⟨(a, n - a), Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp a.property)))⟩)
  · intro a ha
    simp
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Subtype.mk.injEq] at h
    injection h with h'
    exact Subtype.ext h'
  · intro b hb
    have hb' : b.val.1 + b.val.2 = n := Finset.mem_antidiagonal.mp b.property
    have hmem : b.val.1 ∈ Finset.range (n + 1) := by 
      rw [Finset.mem_range]
      omega
    let a : Finset.range (n + 1) := ⟨b.val.1, hmem⟩
    refine ⟨a, ⟨Finset.mem_univ a, ?_⟩⟩
    show (⟨(a, n - a), _⟩ : { x : ℕ × ℕ // x ∈ Finset.antidiagonal n }) = b
    apply Subtype.ext
    rw [Subtype.coe_mk]
    refine Prod.ext rfl ?_
    simp only [show a = ⟨b.val.1, hmem⟩ from rfl]
    omega
  · intro a ha
    simp
    rw [mul_comm (↑(n.choose a.val)) (factorialInverseCoefficient hfac ⟨n, hn⟩)]
    rw [key a.val (Finset.mem_range.mp a.prop)]

end VasiuICM

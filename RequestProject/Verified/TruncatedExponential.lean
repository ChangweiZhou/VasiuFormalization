import RequestProject.Verified.FactorialUnitBinomial

/-!
# Integral truncated exponentials

This file formalizes the truncated-exponential algebra in the proof of
Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`.  It constructs the polynomial over an
arbitrary commutative ring with explicitly invertible small factorials and
proves the scalar one-parameter law from the sole nilpotence hypothesis
`X ^ p = 0`.
-/

namespace VasiuICM

open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Truncated exponential in Proposition `prop:lie-recovery`, §3.2.**
This is `Σ_{i=0}^{p-1} (i!)⁻¹ Xⁱ`, with each inverse supplied canonically by an
explicit factorial-unit witness. -/
noncomputable def truncatedExp (p : ℕ)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) : Module.End R M :=
  ∑ i : Fin p, factorialInverseCoefficient hfac i • X ^ (i : ℕ)

/-- **Evaluation formula for Proposition `prop:lie-recovery`, §3.2.**
The truncated exponential acts by the corresponding finite sum of iterated
endomorphisms. -/
theorem truncatedExp_apply (p : ℕ)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (m : M) :
    truncatedExp p hfac X m =
      ∑ i : Fin p, factorialInverseCoefficient hfac i • (X ^ (i : ℕ)) m := by
  simp [truncatedExp]

/-- **Extensional evaluation principle for Proposition `prop:lie-recovery`,
§3.2.**  Equality of truncated exponentials follows from pointwise equality of
their explicit finite sums. -/
theorem truncatedExp_ext (p : ℕ)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    {X Y : Module.End R M}
    (h : ∀ m, truncatedExp p hfac X m = truncatedExp p hfac Y m) :
    truncatedExp p hfac X = truncatedExp p hfac Y := by
  ext m
  exact h m

/-- **Zero value in Proposition `prop:lie-recovery`, §3.2.**
For positive truncation length, the truncated exponential of zero is the
identity endomorphism. -/
@[simp] theorem truncatedExp_zero {p : ℕ} (hp : 0 < p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R)) :
    truncatedExp p hfac (0 : Module.End R M) = 1 := by
  classical
  rw [truncatedExp, Fintype.sum_eq_single (⟨0, hp⟩ : Fin p)]
  · simp [factorialInverseCoefficient_zero hp]
  · intro b hb
    have hb0 : (b : ℕ) ≠ 0 := by
      intro h
      apply hb
      exact Fin.ext h
    simp [zero_pow hb0]

/-- **First-order truncation in Proposition `prop:lie-recovery`, §3.2.**
At truncation length two the polynomial is exactly `1 + X`. -/
theorem truncatedExp_one_step
    (hfac : ∀ i < 2, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) : truncatedExp 2 hfac X = 1 + X := by
  simp [truncatedExp]
  show factorialInverseCoefficient hfac ⟨0, by norm_num⟩ • 1 + factorialInverseCoefficient hfac ⟨1, by norm_num⟩ • X = 1 + X
  rw [factorialInverseCoefficient_zero (by norm_num : 0 < (2 : ℕ)),
      factorialInverseCoefficient_one (by norm_num : 1 < (2 : ℕ))]
  simp

/-- **High powers vanish in Proposition `prop:lie-recovery`, §3.2.**
The hypothesis `X^p=0` is exactly enough to kill every power whose degree is at
least `p`. -/
theorem pow_eq_zero_of_pow_eq_zero {X : Module.End R M} {p n : ℕ}
    (hX : X ^ p = 0) (hpn : p ≤ n) : X ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpn
  rw [pow_add, hX, zero_mul]

/-- **Scalar power formula used in Proposition `prop:lie-recovery`, §3.2.** -/
theorem smul_pow_end (s : R) (X : Module.End R M) (n : ℕ) :
    (s • X) ^ n = s ^ n • X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    ext m
    simp [Module.End.mul_apply]
    rw [smul_smul, mul_comm]

/-- **Product expansion used in Proposition `prop:lie-recovery`, §3.2.**
The product of two scalar-direction truncated exponentials is the rectangular
double sum indexed by pairs of exponents below `p`. -/
theorem truncatedExp_smul_product_expansion {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (s t : R) :
    truncatedExp p hfac (s • X) * truncatedExp p hfac (t • X) =
      ∑ i : Fin p, ∑ j : Fin p,
        ((factorialInverseCoefficient hfac i * s ^ (i : ℕ)) *
          (factorialInverseCoefficient hfac j * t ^ (j : ℕ))) •
            X ^ ((i : ℕ) + (j : ℕ)) := by
  rw [truncatedExp, truncatedExp]
  simp_rw [smul_pow_end]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul, smul_mul_smul, smul_smul, pow_add]
  ring_nf

/-- **Nilpotent convolution assembly in Proposition `prop:lie-recovery`,
§3.2.**  The rectangular double sum is grouped by total degree. Terms of total
degree at least `p` vanish by `X^p=0`, and the lower antidiagonals are evaluated
by `truncatedExp_coefficient_convolution`. -/
theorem truncatedExp_nilpotent_convolution {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (hX : X ^ p = 0) (s t : R) :
    (∑ i : Fin p, ∑ j : Fin p,
        ((factorialInverseCoefficient hfac i * s ^ (i : ℕ)) *
          (factorialInverseCoefficient hfac j * t ^ (j : ℕ))) •
            X ^ ((i : ℕ) + (j : ℕ))) =
      truncatedExp p hfac ((s + t) • X) := by
  rw [truncatedExp]
  -- Rewrite RHS: ((s + t) • X) ^ n = (s + t)^n • X^n
  have rhs_expand : ∀ n : Fin p, factorialInverseCoefficient hfac n • ((s + t) • X) ^ (n : ℕ) =
      factorialInverseCoefficient hfac n • ((s + t) ^ (n : ℕ)) • X ^ (n : ℕ) := by
    intro n
    rw [smul_pow_end]
  simp_rw [rhs_expand]
  -- Expand (s + t)^n using binomial theorem
  simp_rw [add_pow]
  -- Reorganize LHS: convert double sum to sum over antidiagonals
  -- Use the fact that Fin p × Fin p ≈ Σ n, antidiagonal n ∩ (Fin p × Fin p)
  -- But we'll do this more directly using Finset.sum_sigma'
  -- We need to reorganize: LHS is over square, RHS is over triangle
  -- Filter LHS to i + j < p, then reindex
  have lhs_filter : ∀ i j : Fin p, 
      ((factorialInverseCoefficient hfac i * s ^ (i : ℕ)) * 
       (factorialInverseCoefficient hfac j * t ^ (j : ℕ))) • X ^ ((i : ℕ) + (j : ℕ)) = 
      if (i : ℕ) + (j : ℕ) < p then 
        ((factorialInverseCoefficient hfac i * s ^ (i : ℕ)) * 
         (factorialInverseCoefficient hfac j * t ^ (j : ℕ))) • X ^ ((i : ℕ) + (j : ℕ)) 
      else 0 := by
    intro i j
    by_cases h : (i : ℕ) + (j : ℕ) < p
    · simp [h]
    · have hp : p ≤ (i : ℕ) + (j : ℕ) := not_lt.mp h
      simp [h, pow_eq_zero_of_pow_eq_zero hX hp]
  -- Rewrite LHS using lhs_filter and filter
  rw [show (∑ i : Fin p, ∑ j : Fin p, 
        ((factorialInverseCoefficient hfac i * s ^ (i : ℕ)) * 
         (factorialInverseCoefficient hfac j * t ^ (j : ℕ))) • X ^ ((i : ℕ) + (j : ℕ))) =
      ∑ ij ∈ Finset.univ.filter (fun k : Fin p × Fin p => (k.1 : ℕ) + (k.2 : ℕ) < p),
        ((factorialInverseCoefficient hfac ij.1 * s ^ (ij.1 : ℕ)) * 
         (factorialInverseCoefficient hfac ij.2 * t ^ (ij.2 : ℕ))) • X ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) by
    rw [← Finset.sum_product']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ij _
    exact lhs_filter ij.1 ij.2]
  -- Rewrite RHS as sigma sum
  have rhs_sigma : ∀ x : Fin p, 
      factorialInverseCoefficient hfac x • (∑ m ∈ Finset.range (↑x + 1), s ^ m * t ^ (↑x - m) * ↑(Nat.choose ↑x m)) • X ^ (↑x : ℕ) =
      ∑ m ∈ Finset.range (↑x + 1), 
        (factorialInverseCoefficient hfac x * s ^ m * t ^ (↑x - m) * ↑(Nat.choose ↑x m)) • X ^ (↑x : ℕ) := by
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [smul_comm]
    rw [smul_smul]
    rw [mul_comm, Finset.mul_sum]
    rw [← Finset.sum_smul]
    congr 1
    simp [mul_assoc]
  simp_rw [rhs_sigma]
  -- Convert RHS to sigma sum
  have rhs_to_sigma : (∑ x : Fin p, ∑ m ∈ Finset.range (x + 1),
      (factorialInverseCoefficient hfac x * s ^ m * t ^ (x - m) * ↑(Nat.choose x m)) • X ^ (x : ℕ)) =
    ∑ x ∈ Finset.univ.sigma (fun n : Fin p => Finset.range (n + 1)),
      (factorialInverseCoefficient hfac x.fst * s ^ x.snd * t ^ (x.fst - x.snd) * ↑(Nat.choose x.fst x.snd)) • X ^ (x.fst : ℕ) := by
    rw [Finset.sum_sigma]
  rw [rhs_to_sigma]
  symm
  -- Now establish that LHS filter sum = RHS sigma sum via bijection
  have bij_equiv : (∑ x ∈ Finset.univ.sigma (fun n : Fin p => Finset.range (n + 1)),
      (factorialInverseCoefficient hfac x.fst * s ^ x.snd * t ^ (x.fst - x.snd) * ↑(Nat.choose x.fst x.snd)) • X ^ (x.fst : ℕ)) =
    ∑ ij ∈ Finset.univ.filter (fun k : Fin p × Fin p => (k.1 : ℕ) + (k.2 : ℕ) < p),
      ((factorialInverseCoefficient hfac ij.1 * s ^ (ij.1 : ℕ)) * 
       (factorialInverseCoefficient hfac ij.2 * t ^ (ij.2 : ℕ))) • X ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) := by
    symm
    let fwd : ∀ b : Fin p × Fin p, b ∈ Finset.univ.filter (fun k : Fin p × Fin p => k.1.val + k.2.val < p) → Σ n : Fin p, ℕ := fun ⟨i, j⟩ h => Sigma.mk ⟨i.val + j.val, by simp_all⟩ i.val
    refine Finset.sum_bij fwd ?_ ?_ ?_ ?_
    · -- membership
      intro ⟨i, j⟩ _
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, true_and]
      show i.val < (i.val + j.val) + 1
      omega
    · -- injectivity
      intro a₁ _ a₂ _ h_eq
      try simp only at h_eq
      obtain ⟨h_sum, h_i⟩ := Sigma.mk.inj_iff.mp h_eq
      simp_all [Fin.ext_iff, Prod.ext_iff]
    · -- surjectivity
      intro ⟨n, m⟩ hm
      simp only [Finset.mem_sigma, Finset.mem_range] at hm
      have hm'' : m < p := by omega
      refine ⟨⟨⟨m, hm''⟩, ⟨n.val - m, by omega⟩⟩, ?_, ?_⟩
      · simp; omega
      · simp [fwd]
        exact Fin.ext (by simp; omega)
    · -- function equality
      intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp [fwd]
      -- Need: fac hfac i * s^i * (fac hfac j * t^j) = fac hfac (i+j) * s^i * t^j * C(i+j, i)
      have hij' : i.val + j.val < p := hij
      -- First prove the key identity: fac hfac i * fac hfac j = fac hfac (i+j) * C(i+j, i)
      have key : factorialInverseCoefficient hfac i * factorialInverseCoefficient hfac j =
          factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * ↑(Nat.choose (i.val + j.val) i.val) := by
        -- Direct proof: i! * j! * C(i+j,i) = (i+j)! implies (i!)⁻¹ * (j!)⁻¹ = (i+j)!⁻¹ * C(i+j,i)
        have h1 : factorialInverseCoefficient hfac i * (i.val.factorial : R) = 1 := factorialInverseCoefficient_mul_factorial hfac i
        have h2 : factorialInverseCoefficient hfac j * (j.val.factorial : R) = 1 := factorialInverseCoefficient_mul_factorial hfac j
        have h3 : factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * ((i.val + j.val).factorial : R) = 1 :=
          factorialInverseCoefficient_mul_factorial hfac ⟨i.val + j.val, hij'⟩
        have choose_fact : Nat.choose (i.val + j.val) i.val * i.val.factorial * j.val.factorial = (i.val + j.val).factorial := by
          have hj' : i.val + j.val - i.val = j.val := by omega
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i.val j.val), hj']
        -- Multiply h3 by C(i+j, i) * (i!)⁻¹ * (j!)⁻¹
        have cast_choose_fact : ((Nat.choose (i.val + j.val) i.val : ℕ) * i.val.factorial * j.val.factorial : R) = ((i.val + j.val).factorial : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, choose_fact]
        calc factorialInverseCoefficient hfac i * factorialInverseCoefficient hfac j
            = factorialInverseCoefficient hfac i * factorialInverseCoefficient hfac j * 1 := by ring
          _ = factorialInverseCoefficient hfac i * factorialInverseCoefficient hfac j *
              (factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * ((i.val + j.val).factorial : R)) := by rw [h3]
          _ = factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ *
              (factorialInverseCoefficient hfac i * (i.val.factorial : R)) *
              (factorialInverseCoefficient hfac j * (j.val.factorial : R)) *
              ↑(Nat.choose (i.val + j.val) i.val) := by
              simp_rw [← cast_choose_fact]
              ring
          _ = factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * 1 * 1 * ↑(Nat.choose (i.val + j.val) i.val) := by rw [h1, h2]
          _ = factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * ↑(Nat.choose (i.val + j.val) i.val) := by ring
      -- Now use the key to show the equality
      congr 1
      calc factorialInverseCoefficient hfac i * s ^ i.val * (factorialInverseCoefficient hfac j * t ^ j.val)
          = factorialInverseCoefficient hfac i * factorialInverseCoefficient hfac j * (s ^ i.val * t ^ j.val) := by ring
        _ = factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * ↑(Nat.choose (i.val + j.val) i.val) * (s ^ i.val * t ^ j.val) := by rw [key]
        _ = factorialInverseCoefficient hfac ⟨i.val + j.val, hij'⟩ * s ^ i.val * t ^ j.val * ↑(Nat.choose (i.val + j.val) i.val) := by ring
  rw [bij_equiv]

/-- **Scalar one-parameter law for the root-vector exponential in Proposition
`prop:lie-recovery`, §3.2.**  If `X^p=0`, then all convolution terms of total
degree at least `p` vanish, while the lower-degree terms are identified by the
integral factorial-unit binomial convolution.  No stronger nilpotence or
representation-theoretic hypothesis is used. -/
theorem truncatedExp_smul_mul_truncatedExp_smul {p : ℕ}
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (hX : X ^ p = 0) (s t : R) :
    truncatedExp p hfac (s • X) * truncatedExp p hfac (t • X) =
      truncatedExp p hfac ((s + t) • X) := by
  rw [truncatedExp_smul_product_expansion]
  exact truncatedExp_nilpotent_convolution hfac X hX s t

/-- **Explicit right inverse in Proposition `prop:lie-recovery`, §3.2.** -/
theorem truncatedExp_neg_mul {p : ℕ} (hp : 0 < p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (hX : X ^ p = 0) :
    truncatedExp p hfac X * truncatedExp p hfac (-X) = 1 := by
  have h := truncatedExp_smul_mul_truncatedExp_smul hfac X hX (1 : R) (-1 : R)
  simpa [truncatedExp_zero hp] using! h

/-- **Explicit left inverse in Proposition `prop:lie-recovery`, §3.2.** -/
theorem truncatedExp_mul_neg {p : ℕ} (hp : 0 < p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (hX : X ^ p = 0) :
    truncatedExp p hfac (-X) * truncatedExp p hfac X = 1 := by
  have hneg : (-X) ^ p = 0 := by
    rw [show -X = (-1 : R) • X by simp, smul_pow_end, hX, smul_zero]
  have h := truncatedExp_smul_mul_truncatedExp_smul hfac (-X) hneg (1 : R) (-1 : R)
  simpa [truncatedExp_zero hp] using! h

/-- **Integral invertibility conclusion in Proposition `prop:lie-recovery`,
§3.2.**  The truncated exponential is a unit in the endomorphism ring. -/
theorem truncatedExp_isUnit {p : ℕ} (hp : 0 < p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (hX : X ^ p = 0) :
    IsUnit (truncatedExp p hfac X) := by
  refine isUnit_iff_exists.mpr ?_
  exact ⟨truncatedExp p hfac (-X), truncatedExp_neg_mul hp hfac X hX,
    truncatedExp_mul_neg hp hfac X hX⟩

/-- **Automorphism form of the integral exponential in Proposition
`prop:lie-recovery`, §3.2.** -/
noncomputable def truncatedExp_linearEquiv {p : ℕ} (hp : 0 < p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (hX : X ^ p = 0) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinear (truncatedExp p hfac X) (truncatedExp p hfac (-X))
    (by change truncatedExp p hfac X * truncatedExp p hfac (-X) = 1
        exact truncatedExp_neg_mul hp hfac X hX)
    (by change truncatedExp p hfac (-X) * truncatedExp p hfac X = 1
        exact truncatedExp_mul_neg hp hfac X hX)

end VasiuICM

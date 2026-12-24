import RequestProject.Reuse.WittAdditionPolynomialRecursion

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
local notation "P" => MvPolynomial (Fin 1 × ℕ) ℤ

theorem wittNegationPolynomial_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * WittVector.wittNeg p i ^ (p^(n-i)) =
      -(∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (0,i) : P) ^ (p^(n-i))) := by
  have h := wittStructureInt_prop p (-X (0 : Fin 1)) n
  simpa only [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow,
    bind₁_C_right, bind₁_X_right, map_neg, rename_C, rename_X, WittVector.wittNeg,
    aeval_C, aeval_X, MvPolynomial.algebraMap_eq] using h

theorem wittNegation_weightedHomogeneous (n : ℕ) :
    IsWeightedHomogeneous (fun j : Fin 1 × ℕ => p^j.2) (WittVector.wittNeg p n) (p^n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hterm (i : ℕ) (hi : i ≤ n) :
        IsWeightedHomogeneous (fun j : Fin 1 × ℕ => p^j.2)
          (C ((p:ℤ)^i) * (X (0,i) : P)^(p^(n-i))) (p^n) := by
      have hh := (isWeightedHomogeneous_X (R := ℤ) (fun j : Fin 1 × ℕ => p^j.2) (0,i)).pow (p^(n-i))
      have he : p^(n-i)*p^i=p^n := by rw [← pow_add, Nat.sub_add_cancel hi]
      simpa only [nsmul_eq_mul, Nat.cast_id, he] using! hh.C_mul ((p:ℤ)^i)
    have hr : IsWeightedHomogeneous (fun j : Fin 1 × ℕ => p^j.2)
        (-(∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (0,i) : P)^(p^(n-i)))) (p^n) := by
      apply (weightedHomogeneousSubmodule ℤ (fun j : Fin 1 × ℕ => p^j.2) (p^n)).neg_mem
      exact IsWeightedHomogeneous.sum _ _ _ (fun i hi => hterm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    have hl : IsWeightedHomogeneous (fun j : Fin 1 × ℕ => p^j.2)
        (∑ i ∈ Finset.range n, C ((p:ℤ)^i) * WittVector.wittNeg p i ^ (p^(n-i))) (p^n) := by
      apply IsWeightedHomogeneous.sum
      intro i hi
      have hin : i<n := Finset.mem_range.mp hi
      have hh := (ih i hin).pow (p^(n-i))
      have he : p^(n-i)*p^i=p^n := by rw [← pow_add, Nat.sub_add_cancel hin.le]
      simpa only [nsmul_eq_mul, Nat.cast_id, he] using! hh.C_mul ((p:ℤ)^i)
    intro d hd
    by_contra hn
    have hc := congrArg (fun q => q.coeff d) (wittNegationPolynomial_sum p n)
    beta_reduce at hc
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hl.coeff_eq_zero d hn, hr.coeff_eq_zero d hn, zero_add, coeff_C_mul] at hc
    have hp : (p:ℤ)^n≠0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact hd ((mul_eq_zero.mp hc).resolve_left hp)

end VasiuICM

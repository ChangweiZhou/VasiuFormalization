import RequestProject.Reuse.WittAdditionPolynomialRecursion

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
local notation "P" => MvPolynomial (Fin 2 × ℕ) ℤ

theorem wittMultiplicationPolynomial_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * WittVector.wittMul p i ^ (p^(n-i)) =
      (∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (0,i) : P) ^ (p^(n-i))) *
      ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (1,i) : P) ^ (p^(n-i)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) n
  simpa only [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow,
    bind₁_C_right, bind₁_X_right, rename_C, rename_X, WittVector.wittMul,
    aeval_C, aeval_X, MvPolynomial.algebraMap_eq] using h

theorem wittMultiplication_leftWeightedHomogeneous (n : ℕ) :
    IsWeightedHomogeneous (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0)
      (WittVector.wittMul p n) (p^n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hterm (j : Fin 2) (i : ℕ) (hi : i ≤ n) :
        IsWeightedHomogeneous (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0)
          (C ((p:ℤ)^i) * (X (j,i) : P)^(p^(n-i))) (if j=0 then p^n else 0) := by
      have hh := (isWeightedHomogeneous_X (R := ℤ)
        (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0) (j,i)).pow (p^(n-i))
      have he : p^(n-i)*p^i=p^n := by rw [← pow_add, Nat.sub_add_cancel hi]
      by_cases hj : j=0
      · simpa only [hj, if_pos rfl, if_true, nsmul_eq_mul, Nat.cast_id, he] using! hh.C_mul ((p:ℤ)^i)
      · simpa only [hj, if_false, nsmul_eq_mul, Nat.cast_id, mul_zero] using! hh.C_mul ((p:ℤ)^i)
    have hsum (j : Fin 2) : IsWeightedHomogeneous
        (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0)
        (∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (j,i) : P)^(p^(n-i)))
        (if j=0 then p^n else 0) :=
      IsWeightedHomogeneous.sum _ _ _ (fun i hi => hterm j i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    have hr : IsWeightedHomogeneous (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0)
        ((∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (0,i) : P)^(p^(n-i))) *
         ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (1,i) : P)^(p^(n-i))) (p^n) := by
      simpa using! (hsum 0).mul (hsum 1)
    have hl : IsWeightedHomogeneous (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0)
        (∑ i ∈ Finset.range n, C ((p:ℤ)^i) * WittVector.wittMul p i ^ (p^(n-i))) (p^n) := by
      apply IsWeightedHomogeneous.sum
      intro i hi
      have hin : i<n := Finset.mem_range.mp hi
      have hh := (ih i hin).pow (p^(n-i))
      have he : p^(n-i)*p^i=p^n := by rw [← pow_add, Nat.sub_add_cancel hin.le]
      simpa only [nsmul_eq_mul, Nat.cast_id, he] using! hh.C_mul ((p:ℤ)^i)
    intro d hd
    by_contra hn
    have hc := congrArg (fun q => q.coeff d) (wittMultiplicationPolynomial_sum p n)
    beta_reduce at hc
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hl.coeff_eq_zero d hn, hr.coeff_eq_zero d hn, zero_add, coeff_C_mul] at hc
    have hp : (p:ℤ)^n≠0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact hd ((mul_eq_zero.mp hc).resolve_left hp)

end VasiuICM

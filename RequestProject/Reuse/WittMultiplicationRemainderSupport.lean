import RequestProject.Reuse.WittMultiplicationRemainderWeighted
import RequestProject.Reuse.WeightedMonomialTailBound

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]

theorem wittMultiplication_remainder_support (n : ℕ) (d : (Fin 2 × ℕ) →₀ ℕ)
    (hd : d ∈ (WittVector.polyOfInterest p n).support) :
    2 ≤ Finsupp.weight (fun j : Fin 2 × ℕ => if j.1=0 then 1 else 0) d := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hh := wittMultiplication_remainder_leftWeighted p n (mem_support_iff.mp hd)
  have hs : (∑ j ∈ d.support, d j * (if j.1=0 then p^j.2 else 0)) = p^(n+1) := by
    simpa only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,Nat.cast_id] using! hh
  have hv (j : Fin 2 × ℕ) (hj : j ∈ d.support) :
      (if j.1=0 then p^j.2 else 0) ≤ p^n * (if j.1=0 then 1 else 0) := by
    have hjv : j ∈ (WittVector.polyOfInterest p n).vars := (mem_vars_iff_mem_support j).mpr ⟨d,hd,hj⟩
    have hjb := WittVector.polyOfInterest_vars p n hjv
    have hjn : j.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hjb).2)
    by_cases h : j.1=0
    · simp only [h,if_pos,mul_one]
      exact Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) hp) hjn
    · simp [h]
  have hw : p^n*2 ≤ ∑ j ∈ d.support, d j * (if j.1=0 then p^j.2 else 0) := by
    rw [hs,pow_succ]
    exact Nat.mul_le_mul_left _ hp
  have h := weightedMonomial_tail_bound d.support d
    (fun j : Fin 2 × ℕ => if j.1=0 then p^j.2 else 0)
    (fun j : Fin 2 × ℕ => if j.1=0 then 1 else 0) (p^n) 2
    (pow_pos (Fact.out : p.Prime).pos _) (fun j hj _ => hv j hj) hw
  simpa only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,Nat.cast_id] using! h
end VasiuICM

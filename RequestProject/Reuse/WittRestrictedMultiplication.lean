import RequestProject.Reuse.WittRestrictedAddition
import RequestProject.Reuse.WittMultiplicationLeftWeighted

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittRestricted_mul_tail (J : Ideal A) (x y : WittVector p A)
    (hx : wittIdealRestricted p A J x) (N : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, (x*y).coeff n ∈ J^N := by
  classical
  obtain ⟨K,hK⟩ := hx.2 N
  let v : Fin 2 × ℕ → ℕ := fun j => if j.1=0 then (if K ≤ j.2 then N else 1) else 0
  refine ⟨K+N, ?_⟩
  intro n hn
  rw [WittVector.mul_coeff]
  apply polynomial_supported_eval_mem_ideal_pow A (Fin 2 × ℕ) J v
    (fun j => ![x.coeff,y.coeff] j.1 j.2)
  · rintro ⟨j,i⟩
    fin_cases j
    · dsimp [v]
      split_ifs with hi
      · exact hK i hi
      · simpa only [pow_one] using! hx.1 i
    · simp [v]
  · intro d hd
    have hweight := wittMultiplication_leftWeightedHomogeneous p n (MvPolynomial.mem_support_iff.mp hd)
    change N ≤ ∑ j ∈ d.support, d j * v j
    apply weightedMonomial_tail_bound d.support (fun j => d j)
      (fun j => if j.1=0 then p^j.2 else 0) v (p^K) N
      (pow_pos (Fact.out : p.Prime).pos K)
    · intro j hj hlow
      by_cases hj0 : j.1=0
      · have hnot : ¬K ≤ j.2 := by
          intro hge
          simp only [v, if_pos hj0, if_pos hge] at hlow
          exact (Nat.lt_irrefl N) hlow
        simp only [v, if_pos hj0, if_neg hnot, mul_one]
        exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_of_lt (Nat.lt_of_not_ge hnot))
      · simp [v, hj0]
    · have he : (∑ j ∈ d.support, d j * (if j.1=0 then p^j.2 else 0)) = p^n := by
        simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id] using! hweight
      rw [he]
      calc p^K*N ≤ p^K*p^N := Nat.mul_le_mul_left _ (N.lt_pow_self (Fact.out : p.Prime).one_lt).le
           _ = p^(K+N) := (pow_add _ _ _).symm
           _ ≤ p^n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn

end VasiuICM

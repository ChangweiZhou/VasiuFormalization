import RequestProject.Reuse.WittSectionRestrictedCarrier
import RequestProject.Reuse.WittAdditionWeightedHomogeneous
import RequestProject.Reuse.WeightedMonomialTailBound
import RequestProject.Reuse.PolynomialSupportedIdealEvaluation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittRestricted_add_tail (J : Ideal A) (x y : WittVector p A)
    (hx : wittIdealRestricted p A J x) (hy : wittIdealRestricted p A J y) (N : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, (x+y).coeff n ∈ J^N := by
  classical
  obtain ⟨Kx,hKx⟩ := hx.2 N
  obtain ⟨Ky,hKy⟩ := hy.2 N
  let K := max Kx Ky
  let v : Fin 2 × ℕ → ℕ := fun j => if K ≤ j.2 then N else 1
  refine ⟨K+N, ?_⟩
  intro n hn
  rw [WittVector.add_coeff]
  apply polynomial_supported_eval_mem_ideal_pow A (Fin 2 × ℕ) J v
    (fun j => ![x.coeff,y.coeff] j.1 j.2)
  · rintro ⟨j,i⟩
    dsimp [v]
    split_ifs with hi
    · fin_cases j
      · exact hKx i ((le_max_left _ _).trans hi)
      · exact hKy i ((le_max_right _ _).trans hi)
    · rw [pow_one]
      fin_cases j
      · exact hx.1 i
      · exact hy.1 i
  · intro d hd
    have hweight := wittAddition_weightedHomogeneous p n (MvPolynomial.mem_support_iff.mp hd)
    change N ≤ ∑ j ∈ d.support, d j * v j
    apply weightedMonomial_tail_bound d.support (fun j => d j) (fun j => p^j.2) v (p^K) N
      (pow_pos (Fact.out : p.Prime).pos K)
    · intro j hj hlow
      have hnot : ¬K ≤ j.2 := by
        intro hge
        simp only [v, if_pos hge] at hlow
        exact (Nat.lt_irrefl N) hlow
      simp only [v, if_neg hnot, mul_one]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_of_lt (Nat.lt_of_not_ge hnot))
    · have he : (∑ j ∈ d.support, d j * p^j.2) = p^n := by
        simpa only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id] using! hweight
      rw [he]
      calc p^K*N ≤ p^K*p^N := Nat.mul_le_mul_left _ (N.lt_pow_self (Fact.out : p.Prime).one_lt).le
           _ = p^(K+N) := (pow_add _ _ _).symm
           _ ≤ p^n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn

end VasiuICM

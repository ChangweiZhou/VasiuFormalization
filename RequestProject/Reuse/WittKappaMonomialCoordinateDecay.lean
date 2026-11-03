import RequestProject.Reuse.WittFullKappaTeichmullerGenerators

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span ({(p : Q), π (MvPowerSeries.X (1 : Fin 2))} : Set Q)

theorem wittKappa_positive_monomial_coeff_mem (a b : ℕ) (hab : 0 < a+b) (n : ℕ) :
    (wittFinTwoFullWittKappa p k
      ((MvPowerSeries.X (0 : Fin 2))^a * (MvPowerSeries.X (1 : Fin 2))^b)).coeff n ∈ J := by
  rw [wittFinTwoFullWittKappa_monomial]
  cases n with
  | zero =>
    rw [WittVector.teichmuller_coeff_zero]
    by_cases ha : 0 < a
    · apply Ideal.mul_mem_right
      exact (J).pow_mem_of_mem (Ideal.subset_span (Set.mem_insert _ _)) a ha
    · have hb : 0 < b := by omega
      apply Ideal.mul_mem_left
      exact (J).pow_mem_of_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) b hb
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n)]
    exact (J).zero_mem

theorem wittKappa_monomial_coordinate_decay (a b : ℕ) (N : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M,
      (wittFinTwoFullWittKappa p k
        ((MvPowerSeries.X (0 : Fin 2))^a * (MvPowerSeries.X (1 : Fin 2))^b)).coeff n ∈ J^N := by
  refine ⟨1, ?_⟩
  intro n hn
  rw [wittFinTwoFullWittKappa_monomial, WittVector.teichmuller_coeff_pos p _ _ hn]
  exact (J^N).zero_mem

end VasiuICM

import RequestProject.Reuse.WittSquareZeroGhostCoefficients

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]

theorem wittSquareZero_mul_coeff (A : Type*) [CommRing A]
    (J : Ideal A) (hJ : J^2 = ⊥) (x y : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ J) (n : ℕ) :
    (x*y).coeff n = x.coeff n *
      (∑ i ∈ Finset.range (n+1), (p:A)^i * y.coeff i ^ (p^(n-i))) := by
  cases n with
  | zero => simp [WittVector.mul_coeff_zero]
  | succ n =>
    have h := WittVector.peval_polyOfInterest p n x y
    rw [wittMultiplication_remainder_squareZero p A J hJ x y hx n,
      wittSquareZero_ghost_sum p A J hJ x hx (n+1)] at h
    linear_combination -h
end VasiuICM

import RequestProject.Vasiu.PolynomialOneExtraJetDerivative
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal finite matrix differential contraction depends on A modulo X^N
and B modulo X^(N+1). This is not a differential algebra structure on either
truncated quotient, nor the geometric trace/residue comparison.
New adapter; focused verification recorded separately. -/
namespace VasiuICM.PolynomialJet
open scoped BigOperators
universe v
variable {K : Type*} [CommRing K] {ι : Type v} [Fintype ι]

noncomputable def polynomialTracePair (A B : Matrix ι ι (Polynomial K)) : Polynomial K :=
  ∑ i, ∑ j, A i j * Polynomial.derivative (B j i)

theorem polynomialTracePair_quotient_congr (N : ℕ)
    (A A' B B' : Matrix ι ι (Polynomial K))
    (hA : ∀ i j, Ideal.Quotient.mk (xPowerIdeal K N) (A i j) =
      Ideal.Quotient.mk (xPowerIdeal K N) (A' i j))
    (hB : ∀ i j, Ideal.Quotient.mk (xPowerIdeal K (N + 1)) (B i j) =
      Ideal.Quotient.mk (xPowerIdeal K (N + 1)) (B' i j)) :
    Ideal.Quotient.mk (xPowerIdeal K N) (polynomialTracePair A B) =
      Ideal.Quotient.mk (xPowerIdeal K N) (polynomialTracePair A' B') := by
  classical
  simp only [polynomialTracePair, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA i j, derivative_quotient_congr N (hB j i)]

theorem polynomialTracePair_difference_mem (N : ℕ)
    (A A' B B' : Matrix ι ι (Polynomial K))
    (hA : ∀ i j, A i j - A' i j ∈ xPowerIdeal K N)
    (hB : ∀ i j, B i j - B' i j ∈ xPowerIdeal K (N + 1)) :
    polynomialTracePair A B - polynomialTracePair A' B' ∈ xPowerIdeal K N :=
  Ideal.Quotient.eq.mp (polynomialTracePair_quotient_congr N A A' B B'
    (fun i j => Ideal.Quotient.eq.mpr (hA i j))
    (fun i j => Ideal.Quotient.eq.mpr (hB i j)))

end VasiuICM.PolynomialJet
#print axioms VasiuICM.PolynomialJet.polynomialTracePair_quotient_congr
#print axioms VasiuICM.PolynomialJet.polynomialTracePair_difference_mem


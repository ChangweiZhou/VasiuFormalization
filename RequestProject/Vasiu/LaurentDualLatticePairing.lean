import RequestProject.Vasiu.LaurentDualLattice

/-! Exact infinity differential pairing compatibility. The two negative signs
and T-exponents cancel; no trace-perfectness or sheaf input is used. -/
noncomputable section
universe u v
open scoped BigOperators Matrix
namespace VasiuICM.LaurentDuality
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

 theorem dualLattice_pairing
    (G : Matrix ι ι (LaurentPolynomial K)) (r q v : ι → LaurentPolynomial K)
    (hq : q = fun i => -LaurentPolynomial.T (2 : ℤ) * (G.transpose.mulVec r) i) :
    (-LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial K) * dotProduct q v =
      dotProduct r (G.mulVec v) := by
  have hd : dotProduct (fun i => -LaurentPolynomial.T (2 : ℤ) *
      (G.transpose.mulVec r) i) v =
      (-LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial K) *
        dotProduct (G.transpose.mulVec r) v := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  have hc : (-LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial K) *
      (-LaurentPolynomial.T (2 : ℤ)) = 1 := by
    rw [neg_mul_neg, ← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  rw [hq, hd, ← mul_assoc, hc, one_mul, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

 theorem dualLattice_polynomial_pairing
    (G : Matrix ι ι (LaurentPolynomial K)) (p₀ pInf : ι → Polynomial K)
    (h : inversePolynomialVector pInf = fun i =>
      -LaurentPolynomial.T (2 : ℤ) * (G.transpose.mulVec (polynomialVector p₀)) i)
    (v : ι → LaurentPolynomial K) :
    (-LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial K) *
        dotProduct (inversePolynomialVector pInf) v =
      dotProduct (polynomialVector p₀) (G.mulVec v) :=
  dualLattice_pairing G (polynomialVector p₀) (inversePolynomialVector pInf) v h

end VasiuICM.LaurentDuality
#print axioms VasiuICM.LaurentDuality.dualLattice_polynomial_pairing

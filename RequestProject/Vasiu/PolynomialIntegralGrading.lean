import RequestProject.Vasiu.NatGradingIntMultiplication
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
universe u v
open DirectSum
namespace VasiuICM
variable (ι : Type u) (R : Type v) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original polynomial grading, genuinely extended by zero in negative degrees. -/
abbrev polynomialIntegralPiece : ℤ → AddSubgroup (MvPolynomial ι R) :=
  natGradingIntPiece (MvPolynomial.homogeneousSubmodule ι R)

instance polynomialIntegralPiece_decomposition :
    DirectSum.Decomposition (polynomialIntegralPiece ι R) :=
  natGradingIntPiece_decomposition (MvPolynomial.homogeneousSubmodule ι R)

instance polynomialIntegralPiece_gradedMul :
    SetLike.GradedMul (polynomialIntegralPiece ι R) :=
  natGradingIntPiece_gradedMul (MvPolynomial.homogeneousSubmodule ι R)

@[simp] theorem polynomialIntegralPiece_nat (n : ℕ) (f : MvPolynomial ι R) :
    f ∈ polynomialIntegralPiece ι R (n : ℤ) ↔
      f ∈ MvPolynomial.homogeneousSubmodule ι R n := Iff.rfl

@[simp] theorem polynomialIntegralPiece_negSucc (n : ℕ) (f : MvPolynomial ι R) :
    f ∈ polynomialIntegralPiece ι R (Int.negSucc n) ↔ f = 0 := Iff.rfl

end VasiuICM
#print axioms VasiuICM.polynomialIntegralPiece_decomposition
#print axioms VasiuICM.polynomialIntegralPiece_gradedMul

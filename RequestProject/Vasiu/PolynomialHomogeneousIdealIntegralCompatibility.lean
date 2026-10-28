import RequestProject.Vasiu.PolynomialIntegralGrading
import RequestProject.Vasiu.NatGradingIntComponentReadback
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

noncomputable section
universe u v
namespace VasiuICM
variable (ι : Type u) (R : Type v) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem polynomial_homogeneousIdeal_integral_compatibility
    (I : Ideal (MvPolynomial ι R))
    (hI : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι R) I) :
    Submodule.IsHomogeneous I (polynomialIntegralPiece ι R) :=
  homogeneousSubmodule_natGradingInt (MvPolynomial.homogeneousSubmodule ι R) I hI

/-- Literal positive-degree coefficients agree with the original polynomial grading. -/
theorem polynomialIntegral_decompose_nat (n : ℕ) (f : MvPolynomial ι R) :
    (DirectSum.decompose (polynomialIntegralPiece ι R) f (n : ℤ) : MvPolynomial ι R) =
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule ι R) f n : MvPolynomial ι R) :=
  natGradingInt_decompose_nat (MvPolynomial.homogeneousSubmodule ι R) n f

end VasiuICM
#print axioms VasiuICM.polynomial_homogeneousIdeal_integral_compatibility

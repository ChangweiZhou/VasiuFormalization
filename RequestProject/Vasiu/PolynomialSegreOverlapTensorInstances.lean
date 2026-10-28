import RequestProject.Vasiu.PolynomialSegreOverlapCoordinates

/-! Named native structures on the actual double-coordinate overlap tensor
prevent elaboration from choosing incompatible implicit structure paths. -/
noncomputable section
universe u v w
open HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra polynomialAwayCoefficientAlgebra
variable {R : Type u} [CommRing R] {σ : Type v} {τ : Type w}

instance polynomialSegreOverlapTensor_commRing (i i' : σ) (j j' : τ) :
    CommRing (PolynomialSegreOverlapTensor (R := R) i i' j j') :=
  Algebra.TensorProduct.instCommRing (R := R)
    (A := Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i'))
    (B := Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j'))

instance polynomialSegreOverlapTensor_algebra (i i' : σ) (j j' : τ) :
    Algebra R (PolynomialSegreOverlapTensor (R := R) i i' j j') :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R)
    (A := Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i'))
    (B := Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j'))

end VasiuICM
#print axioms VasiuICM.polynomialSegreOverlapTensor_commRing
#print axioms VasiuICM.polynomialSegreOverlapTensor_algebra

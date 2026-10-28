import RequestProject.Vasiu.PolynomialSegreChartCore
noncomputable section
universe u v w
open HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable {R : Type u} [CommRing R] {σ : Type v} {τ : Type w}

theorem polynomialSegreChartMap_ratio (i : σ) (j : τ) (s : σ) (t : τ) :
    polynomialSegreChartMap (R := R) i j (polynomialCoordinateAwayRatio (R := R) (i,j) (s,t)) =
      polynomialCoordinateAwayRatio (R := R) i s ⊗ₜ[R] polynomialCoordinateAwayRatio (R := R) j t :=
  polynomialCoordinateAwayEvaluation_ratio_of_one (algebraMap R (PolynomialSegreChartTensor (R := R) i j))
    (polynomialSegreChartCoordinate (R := R) i j) (i,j) _
    (polynomialSegreChartCoordinate_pivot (R := R) i j) (s,t)

theorem polynomialSegreChartMap_constant (i : σ) (j : τ) (r : R) :
    polynomialSegreChartMap (R := R) i j (polynomialCoordinateAwayConstants (R := R) (i,j) r) =
      algebraMap R (PolynomialSegreChartTensor (R := R) i j) r :=
  polynomialCoordinateAwayEvaluation_constant (algebraMap R (PolynomialSegreChartTensor (R := R) i j))
    (polynomialSegreChartCoordinate (R := R) i j) (i,j) _ r

def polynomialSegreChartAlgHom (i : σ) (j : τ) :
    Away (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (i,j)) →ₐ[R]
      PolynomialSegreChartTensor (R := R) i j :=
  { polynomialSegreChartMap i j with commutes' := polynomialSegreChartMap_constant i j }

end VasiuICM
#print axioms VasiuICM.polynomialSegreChartMap_ratio
#print axioms VasiuICM.polynomialSegreChartMap_constant
#print axioms VasiuICM.polynomialSegreChartAlgHom

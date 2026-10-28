import RequestProject.Vasiu.PolynomialCoordinateAwayEvaluation
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
universe u v w
open HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Literal structural chart algebra, through original graded constants. -/
local instance segreCoordinateChartAlgebra (R : Type u) [CommRing R]
    {σ : Type v} (i : σ) :
    Algebra R (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) :=
  (polynomialCoordinateAwayConstants (R := R) i).toAlgebra

variable {R : Type u} [CommRing R] {σ : Type v} {τ : Type w}

abbrev PolynomialSegreChartTensor (i : σ) (j : τ) :=
  Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) ⊗[R]
    Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j)

/-- Named native tensor structures avoid repeated expansion of the two Away charts. -/
instance polynomialSegreChartTensor_commRing (i : σ) (j : τ) :
    CommRing (PolynomialSegreChartTensor (R := R) i j) :=
  Algebra.TensorProduct.instCommRing (R := R)
    (A := Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    (B := Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j))

instance polynomialSegreChartTensor_algebra (i : σ) (j : τ) :
    Algebra R (PolynomialSegreChartTensor (R := R) i j) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R)
    (A := Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    (B := Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j))

def polynomialSegreChartCoordinate (i : σ) (j : τ) (st : σ × τ) :
    PolynomialSegreChartTensor (R := R) i j :=
  polynomialCoordinateAwayRatio (R := R) i st.1 ⊗ₜ[R] polynomialCoordinateAwayRatio (R := R) j st.2

theorem polynomialSegreChartCoordinate_pivot (i : σ) (j : τ) :
    polynomialSegreChartCoordinate (R := R) i j (i,j) = 1 := by
  simp only [polynomialSegreChartCoordinate,polynomialCoordinateAwayRatio_self,
    Algebra.TensorProduct.one_def]

/-- Actual Segre map on the product affine chart, from the target's degree
zero homogeneous localization to the tensor of the two ORIGINAL Away charts. -/
def polynomialSegreChartMap (i : σ) (j : τ) :
    Away (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (i,j)) →+*
      PolynomialSegreChartTensor (R := R) i j :=
  polynomialCoordinateAwayEvaluation (algebraMap R (PolynomialSegreChartTensor (R := R) i j)) (polynomialSegreChartCoordinate (R := R) i j) (i,j)
    (by rw [polynomialSegreChartCoordinate_pivot]; exact isUnit_one)

end VasiuICM
#print axioms VasiuICM.polynomialSegreChartMap

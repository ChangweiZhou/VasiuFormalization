import Mathlib.RingTheory.TensorProduct.Maps
import RequestProject.Vasiu.PolynomialSegreChartMap
import RequestProject.Vasiu.PolynomialCoordinateOverlapRatios

/-! Actual tensor-chart overlap maps and normalized Segre coordinate
transitions, over arbitrary coefficient rings. -/
noncomputable section
universe u v w
open HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {σ : Type v} {τ : Type w}

local instance polynomialAwayCoefficientAlgebra {η : Type*} (f : MvPolynomial η R) :
    Algebra R (Away (MvPolynomial.homogeneousSubmodule η R) f) :=
  ((fromZeroRingHom (MvPolynomial.homogeneousSubmodule η R) _).comp
    (algebraMap R (MvPolynomial.homogeneousSubmodule η R 0))).toAlgebra

def polynomialCoordinateOverlapLeftAlgHom (i i' : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) →ₐ[R]
      Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') where
  __ := polynomialCoordinateOverlapLeft (R := R) i i'
  commutes' r := awayMap_fromZeroRingHom ..

def polynomialCoordinateOverlapRightAlgHom (i i' : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i') →ₐ[R]
      Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') where
  __ := polynomialCoordinateOverlapRight (R := R) i i'
  commutes' r := awayMap_fromZeroRingHom ..

abbrev PolynomialSegreOverlapTensor (i i' : σ) (j j' : τ) :=
  Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') ⊗[R]
    Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j')

def polynomialSegreOverlapLeft (i i' : σ) (j j' : τ) :
    PolynomialSegreChartTensor (R := R) i j →ₐ[R] PolynomialSegreOverlapTensor (R := R) i i' j j' :=
  Algebra.TensorProduct.map (polynomialCoordinateOverlapLeftAlgHom i i')
    (polynomialCoordinateOverlapLeftAlgHom j j')

def polynomialSegreOverlapRight (i i' : σ) (j j' : τ) :
    PolynomialSegreChartTensor (R := R) i' j' →ₐ[R] PolynomialSegreOverlapTensor (R := R) i i' j j' :=
  Algebra.TensorProduct.map (polynomialCoordinateOverlapRightAlgHom i i')
    (polynomialCoordinateOverlapRightAlgHom j j')

def polynomialSegreOverlapTransition (i i' : σ) (j j' : τ) :
    PolynomialSegreOverlapTensor (R := R) i i' j j' :=
  polynomialCoordinateOverlapLeft (R := R) i i' (polynomialCoordinateAwayRatio i i') ⊗ₜ[R]
    polynomialCoordinateOverlapLeft (R := R) j j' (polynomialCoordinateAwayRatio j j')

theorem polynomialSegreOverlapTransition_isUnit (i i' : σ) (j j' : τ) :
    IsUnit (polynomialSegreOverlapTransition (R := R) i i' j j') := by
  have hx := (polynomialCoordinateOverlapRatio_isUnit (R := R) i i').map
    (Algebra.TensorProduct.includeLeft :
      Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') →ₐ[R]
        PolynomialSegreOverlapTensor (R := R) i i' j j')
  have hy := (polynomialCoordinateOverlapRatio_isUnit (R := R) j j').map
    (Algebra.TensorProduct.includeRight :
      Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j') →ₐ[R]
        PolynomialSegreOverlapTensor (R := R) i i' j j')
  simpa only [polynomialSegreOverlapTransition,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using hx.mul hy

theorem polynomialSegreOverlapCoordinates_rescale (i i' : σ) (j j' : τ) (st : σ × τ) :
    polynomialSegreOverlapLeft (R := R) i i' j j' (polynomialSegreChartCoordinate (R := R) i j st) =
      polynomialSegreOverlapTransition (R := R) i i' j j' *
        polynomialSegreOverlapRight (R := R) i i' j j'
          (polynomialSegreChartCoordinate (R := R) i' j' st) := by
  simp only [polynomialSegreOverlapLeft,polynomialSegreOverlapRight,polynomialSegreChartCoordinate,
    Algebra.TensorProduct.map_tmul,polynomialSegreOverlapTransition,
    Algebra.TensorProduct.tmul_mul_tmul]
  change polynomialCoordinateOverlapLeft (R := R) i i' (polynomialCoordinateAwayRatio i st.1) ⊗ₜ[R]
      polynomialCoordinateOverlapLeft (R := R) j j' (polynomialCoordinateAwayRatio j st.2) = _
  rw [polynomialCoordinateOverlapRatio_transition (R := R) i i' st.1,
    polynomialCoordinateOverlapRatio_transition (R := R) j j' st.2]
  rfl

end VasiuICM
#print axioms VasiuICM.polynomialSegreOverlapTransition_isUnit
#print axioms VasiuICM.polynomialSegreOverlapCoordinates_rescale

import RequestProject.Vasiu.MatrixDifferentialTrace
import RequestProject.Vasiu.PolynomialMatrixTraceJetCongruence
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The literal polynomial coefficient of the already constructed regular
finite-free differential trace is the checked finite matrix contraction. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace
open scoped BigOperators
variable (K : Type*) {B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem polynomialCoefficient_differentialTrace_smul_D
    (e : Module.Basis ι (Polynomial K) B) (b c : B) :
    KaehlerDifferential.polynomialEquiv K
      (differentialTrace K e (b • KaehlerDifferential.D K B c)) =
    PolynomialJet.polynomialTracePair
      (Algebra.leftMulMatrix e b) (Algebra.leftMulMatrix e c) := by
  rw [differentialTrace_smul_D]
  simp only [tracePair, entryDerivative, map_sum, map_smul,
    KaehlerDifferential.polynomialEquiv_D, smul_eq_mul,
    PolynomialJet.polynomialTracePair]
end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_differentialTrace_smul_D

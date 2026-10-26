import RequestProject.Vasiu.PolynomialDifferentialTraceCoefficient
import RequestProject.Vasiu.PolynomialJetDerivation
import RequestProject.Vasiu.WholeAlgebraQuotientBasis

/-! Actual finite-jet multiplication matrices compute the reduction of the
regular differential trace coefficient. Both quotient bases and scalar actions
are constructed, not comparison hypotheses. New adapter; focused verification
recorded separately. -/
noncomputable section
universe v
namespace VasiuICM.PolynomialJet

theorem jetReduction_scalarTower (K : Type*) [CommRing K] (N : ℕ) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    IsScalarTower K (Polynomial K ⧸ xPowerIdeal K (N + 1))
      (Polynomial K ⧸ xPowerIdeal K N) := by
  letI := (jetReduction K N).toRingHom.toAlgebra
  constructor
  intro k a b
  change jetReduction K N (k • a) * b = k • (jetReduction K N a * b)
  have h : jetReduction K N (k • a) = k • jetReduction K N a :=
    (jetReduction K N).toLinearMap.map_smul k a
  rw [h, smul_mul_assoc]

end VasiuICM.PolynomialJet

namespace VasiuICM.MatrixDifferentialTrace
open PolynomialJet
variable (K : Type*) {B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem polynomialCoefficient_differentialTrace_actualJetMatrices
    (N : ℕ) (e : Module.Basis ι (Polynomial K) B) (c d : B) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    letI := jetReduction_scalarTower K N
    Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K
          (differentialTrace K e (c • KaehlerDifferential.D K B d))) =
      tracePair
        (Algebra.leftMulMatrix (quotientAlgebraBasis (xPowerIdeal K (N + 1)) e)
          (Ideal.Quotient.mk
            ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) c))
        (entryDerivative (jetDerivative K N)
          (Algebra.leftMulMatrix (quotientAlgebraBasis (xPowerIdeal K (N + 1)) e)
            (Ideal.Quotient.mk
              ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) d))) := by
  letI := (jetReduction K N).toRingHom.toAlgebra
  letI := jetReduction_scalarTower K N
  rw [polynomialCoefficient_differentialTrace_smul_D,
    quotientAlgebraBasis_leftMulMatrix, quotientAlgebraBasis_leftMulMatrix]
  simp only [polynomialTracePair, tracePair, entryDerivative, map_sum, map_mul,
    Matrix.map_apply, jetDerivative_mk, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]
  rfl

end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.PolynomialJet.jetReduction_scalarTower
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_differentialTrace_actualJetMatrices


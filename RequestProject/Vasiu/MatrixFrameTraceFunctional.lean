import RequestProject.Vasiu.MatrixFieldDifferentialTraceComparison
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The functional of the actual matrix differential trace in a supplied
source differential coordinate has h-multiple equal to ordinary trace. -/
noncomputable section
universe u v w
namespace VasiuICM.MatrixDifferentialTrace
variable (K : Type u) [CommRing K] (B : Type v) [CommRing B]
  [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
  {ι : Type w} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι (Polynomial K) B)
  (e : Ω[B⁄K] ≃ₗ[B] B)

 def frameTraceFunctional : B →ₗ[Polynomial K] Polynomial K :=
  (KaehlerDifferential.polynomialEquiv K).toLinearMap.comp
    ((differentialTrace K b).comp (e.symm.toLinearMap.restrictScalars (Polynomial K)))

 theorem frameTraceFunctional_multiple (c : B) :
    frameTraceFunctional K B b e
      (e (KaehlerDifferential.D K B (algebraMap (Polynomial K) B Polynomial.X)) * c) =
      Algebra.trace (Polynomial K) B c := by
  have he : e.symm
      (e (KaehlerDifferential.D K B (algebraMap (Polynomial K) B Polynomial.X)) * c) =
      c • KaehlerDifferential.D K B (algebraMap (Polynomial K) B Polynomial.X) := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul]
    change _ = c * _
    exact mul_comm _ _
  change KaehlerDifferential.polynomialEquiv K (differentialTrace K b (e.symm _)) = _
  rw [he, differentialTrace_smul_D_algebraMap, map_smul,
    KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]
  exact mul_one _

end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.frameTraceFunctional_multiple

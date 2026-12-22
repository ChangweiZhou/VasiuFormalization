import RequestProject.Vasiu.MarkedPeriodClassifierEqualityCongruence
import RequestProject.Vasiu.PeriodLatticeMarkedMatrixReduction

/-! Equality of actual ordered marked period classifiers produces an integer
scaling matrix congruent to the identity. Source is J, target is K; columns
express C.u times (1, period J) in the target basis (1, period K).
-/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularHodgePeriod PeriodLatticeHomothetyIntegralMatrix
open PeriodLatticeVariableChangeWitness PeriodLatticeMarkedMatrixReduction
open WeierstrassCurve

def variableChangeIntegralMatrix (J K : HodgeDomain) (C : VariableChange ℂ)
    (hC : C • model J = model K) : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  integralMatrix (L := periodPair K) (K := periodPair J) (Units.ne_zero C.u)
    (lattice_mem_variableChange C hC)

 theorem variableChangeIntegralMatrix_periods (J K : HodgeDomain) (C : VariableChange ℂ)
    (hC : C • model J = model K) :
    ((variableChangeIntegralMatrix J K C hC) 0 0 : ℂ) +
      ((variableChangeIntegralMatrix J K C hC) 1 0 : ℂ) * period K = (C.u : ℂ) ∧
    ((variableChangeIntegralMatrix J K C hC) 0 1 : ℂ) +
      ((variableChangeIntegralMatrix J K C hC) 1 1 : ℂ) * period K =
        (C.u : ℂ) * period J := by
  simpa only [variableChangeIntegralMatrix, periodPair_ω₁, periodPair_ω₂, mul_one] using!
    integralMatrix_periods (L := periodPair K) (K := periodPair J)
      (Units.ne_zero C.u) (lattice_mem_variableChange C hC)

 theorem variableChangeIntegralMatrix_mod_three (J K : HodgeDomain) (C : VariableChange ℂ)
    (hC : C • model J = model K)
    (h0 : ((C.u : ℂ)-1)/3 ∈ (periodPair K).lattice)
    (h1 : ((C.u : ℂ)*period J-period K)/3 ∈ (periodPair K).lattice) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))
      (variableChangeIntegralMatrix J K C hC) = 1 := by
  have hm := marked_matrix_reduction (L := periodPair K) (K := periodPair J)
    (Units.ne_zero C.u) (lattice_mem_variableChange C hC)
    (1 : Matrix (Fin 2) (Fin 2) ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) (by
      intro j
      fin_cases j
      · simpa [Matrix.one_apply, periodPair] using! h0
      · simpa [Matrix.one_apply, periodPair] using! h1)
  apply Units.ext
  change (variableChangeIntegralMatrix J K C hC).val.map (Int.castRingHom (ZMod 3)) = 1
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 3)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [hone, mul_one] at hm
  exact hm

 theorem exists_integralMatrix_of_markedPeriodClassifyingMap_eq
    (J K : HodgeDomain) (he : markedPeriodClassifyingMap J = markedPeriodClassifyingMap K) :
    ∃ (C : VariableChange ℂ) (A : Matrix.GeneralLinearGroup (Fin 2) ℤ),
      C • model J = model K ∧
      (A 0 0 : ℂ) + (A 1 0 : ℂ)*period K = (C.u : ℂ) ∧
      (A 0 1 : ℂ) + (A 1 1 : ℂ)*period K = (C.u : ℂ)*period J ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A = 1 := by
  obtain ⟨C,hC,h0,h1⟩ :=
    exists_variableChange_congruence_of_markedPeriodClassifyingMap_eq J K he
  obtain ⟨hc0,hc1⟩ := variableChangeIntegralMatrix_periods J K C hC
  exact ⟨C,variableChangeIntegralMatrix J K C hC,hC,hc0,hc1,
    variableChangeIntegralMatrix_mod_three J K C hC h0 h1⟩

#print axioms variableChangeIntegralMatrix_mod_three
#print axioms exists_integralMatrix_of_markedPeriodClassifyingMap_eq
end VasiuICM.StandardModularPeriodUniformization

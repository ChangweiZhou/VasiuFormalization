import RequestProject.Vasiu.ResidualPeriodClassifierEqualityCongruence
import RequestProject.Vasiu.MarkedPeriodClassifierIntegralMatrix

/-! The actual residual classifier determines a produced integral matrix A
with reduction(A) * g = h. Entrywise integer lifts of residual markings are
used only as coefficient vectors, never as purported integral GL2 lifts. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularHodgePeriod PeriodLatticeVariableChangeWitness
open PeriodLatticeMarkedMatrixReduction WeierstrassCurve

 theorem residualIntegerMatrix_map (g : ResidualLevelThreeBasis) :
    (residualIntegerMatrix g).map (Int.castRingHom (ZMod 3)) = g.val := by
  ext i j
  exact residualIntegerMatrix_cast g i j

 theorem variableChangeIntegralMatrix_residual (J K : HodgeDomain)
    (C : VariableChange ℂ) (hC : C • model J = model K)
    (g h : ResidualLevelThreeBasis)
    (hmark : ∀ j : Fin 2,
      ((C.u : ℂ)*((residualIntegerMatrix g 0 j : ℂ)+
        (residualIntegerMatrix g 1 j : ℂ)*period J)-
        ((residualIntegerMatrix h 0 j : ℂ)+
        (residualIntegerMatrix h 1 j : ℂ)*period K))/3 ∈ (periodPair K).lattice) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))
      (variableChangeIntegralMatrix J K C hC) * g = h := by
  have hm := marked_matrix_reduction (L := periodPair K) (K := periodPair J)
    (Units.ne_zero C.u) (lattice_mem_variableChange C hC)
    (residualIntegerMatrix g) (residualIntegerMatrix h) (by
      intro j
      simpa only [periodPair_ω₁, periodPair_ω₂, mul_one] using! hmark j)
  rw [residualIntegerMatrix_map, residualIntegerMatrix_map] at hm
  apply Units.ext
  exact hm

 theorem exists_integralMatrix_of_residualPeriodClassifyingMap_eq
    (J K : HodgeDomain) (g h : ResidualLevelThreeBasis)
    (he : residualPeriodClassifyingMap J g = residualPeriodClassifyingMap K h) :
    ∃ (C : VariableChange ℂ) (A : Matrix.GeneralLinearGroup (Fin 2) ℤ),
      C • model J = model K ∧
      (A 0 0 : ℂ)+(A 1 0 : ℂ)*period K = (C.u : ℂ) ∧
      (A 0 1 : ℂ)+(A 1 1 : ℂ)*period K = (C.u : ℂ)*period J ∧
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A * g = h := by
  obtain ⟨C,hC,hmark⟩ :=
    exists_variableChange_congruence_of_residualPeriodClassifyingMap_eq J K g h he
  obtain ⟨hc0,hc1⟩ := variableChangeIntegralMatrix_periods J K C hC
  exact ⟨C,variableChangeIntegralMatrix J K C hC,hC,hc0,hc1,
    variableChangeIntegralMatrix_residual J K C hC g h hmark⟩

#print axioms variableChangeIntegralMatrix_residual
#print axioms exists_integralMatrix_of_residualPeriodClassifyingMap_eq
end VasiuICM.StandardModularPeriodUniformization

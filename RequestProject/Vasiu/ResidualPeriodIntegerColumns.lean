import RequestProject.Vasiu.StandardModularResidualPeriodMarking

/-! Canonical integer representatives of each residual matrix entry. This is
an integer MATRIX, not a chosen lift to GL2(Z). -/
namespace VasiuICM.StandardModularPeriodUniformization
noncomputable section

 def residualIntegerMatrix (g : ResidualLevelThreeBasis) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => (g i j).val

 theorem residualIntegerMatrix_cast (g : ResidualLevelThreeBasis) (i j : Fin 2) :
    ((residualIntegerMatrix g i j : ℤ) : ZMod 3) = g i j := by
  simp [residualIntegerMatrix]

 theorem residualPeriodPoint_first_column (J : ModularCurveShimura.HodgeDomain)
    (g : ResidualLevelThreeBasis) :
    residualPeriodPoint J g (1,0) =
      thirdPeriodPoint J (residualIntegerMatrix g 0 0) (residualIntegerMatrix g 1 0) := by
  change (periodThreeTorsionEquiv J (residualBasisChange g (1,0))).val = _
  rw [residualBasisChange_apply]
  simp only [mul_one,mul_zero,add_zero]
  rw [←residualIntegerMatrix_cast g 0 0,←residualIntegerMatrix_cast g 1 0]
  exact periodThreeTorsionMap_intCast J _ _

 theorem residualPeriodPoint_second_column (J : ModularCurveShimura.HodgeDomain)
    (g : ResidualLevelThreeBasis) :
    residualPeriodPoint J g (0,1) =
      thirdPeriodPoint J (residualIntegerMatrix g 0 1) (residualIntegerMatrix g 1 1) := by
  change (periodThreeTorsionEquiv J (residualBasisChange g (0,1))).val = _
  rw [residualBasisChange_apply]
  simp only [mul_one,mul_zero,zero_add]
  rw [←residualIntegerMatrix_cast g 0 1,←residualIntegerMatrix_cast g 1 1]
  exact periodThreeTorsionMap_intCast J _ _

end
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.residualPeriodPoint_first_column
#print axioms VasiuICM.StandardModularPeriodUniformization.residualPeriodPoint_second_column

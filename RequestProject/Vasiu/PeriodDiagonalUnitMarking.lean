import RequestProject.Vasiu.PeriodArbitraryMatrixMarking
import RequestProject.Vasiu.GeneralLinearDiagonalUnit

/-! Literal unit-scaled FIRST generator and unchanged second generator,
retained explicitly when comparing equal cyclic kernels. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass IntegralMatrixReduction

 theorem periodDiagonalUnit_first (J : HodgeDomain) (N : ℕ) (hN : 0 < N) (u : (ZMod N)ˣ) :
    periodLevelMatrixPoint J N hN (diagonalUnit u) (1,0) =
      periodLevelPoint J N (u.val.val) 0 := by
  rw [periodLevelMatrixPoint_first]
  simp [diagonalUnit]

 theorem periodDiagonalUnit_second (J : HodgeDomain) (N : ℕ) (hN : 0 < N) (u : (ZMod N)ˣ) :
    periodLevelMatrixPoint J N hN (diagonalUnit u) (0,1) =
      periodLevelPoint J N 0 1 := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [periodLevelMatrixPoint_second]
  apply periodLevelPoint_congr J N hN <;> simp [diagonalUnit]

 theorem periodDiagonalUnit_first_nsmul (J : HodgeDomain) (N : ℕ) (hN : 0 < N) (u : (ZMod N)ˣ) :
    periodLevelMatrixPoint J N hN (diagonalUnit u) (1,0) =
      u.val.val • periodLevelPoint J N 1 0 := by
  rw [periodDiagonalUnit_first]
  unfold periodLevelPoint
  rw [← map_nsmul]
  congr 1
  simp only [nsmul_eq_mul,Int.cast_natCast,Int.cast_zero,Int.cast_one,zero_mul,add_zero]
  ring

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodDiagonalUnit_first_nsmul
#print axioms VasiuICM.StandardModularPeriodUniformization.periodDiagonalUnit_second

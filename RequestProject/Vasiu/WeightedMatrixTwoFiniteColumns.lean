import RequestProject.Vasiu.WeightedMatrixTwoKernelPreimage
import RequestProject.Vasiu.MiddleCyclicCoefficientLiftShift

/-! Columns of the full weighted matrix modulo the ORIGINAL total level.
No division by a degree or assertion that a natural lift is invertible. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex
variable (e m s d : ℕ) [NeZero (e*m)] (hms : m=s*d)
  (A : Matrix (Fin 2) (Fin 2) (ZMod (e*m)))

theorem weightedMatrixTwo_columnFirst :
    ((weightedMatrixTwo e d s A) 0 0,(weightedMatrixTwo e d s A) 1 0) =
      ((s : ZMod (e*m))*A 0 0,(s : ZMod (e*m))*(e : ZMod (e*m))*A 1 0) := by
  have h := weightedMatrixTwo_pairMap e d s A 1 0
  simpa only [pairMap,mul_one,mul_zero,add_zero] using! h

include hms in
theorem weightedMatrixTwo_columnSecond :
    ((weightedMatrixTwo e d s A) 0 1,(weightedMatrixTwo e d s A) 1 1) =
      (A 0 1).val • middleCyclicCoefficientFirst e m := by
  have hsd : (s : ZMod (e*m))*(d : ZMod (e*m)) = (m : ZMod (e*m)) := by
    rw [← Nat.cast_mul,← hms]
  have hem : (e : ZMod (e*m))*(m : ZMod (e*m)) = 0 := by
    rw [← Nat.cast_mul,ZMod.natCast_self]
  have hc := weightedMatrixTwo_pairMap e d s A 0 1
  have hcol : ((weightedMatrixTwo e d s A) 0 1,(weightedMatrixTwo e d s A) 1 1) =
      ((s : ZMod (e*m))*d*A 0 1,(s : ZMod (e*m))*e*(d*A 1 1)) := by
    simpa only [pairMap,mul_zero,mul_one,zero_add,mul_assoc] using! hc
  rw [hcol]
  apply Prod.ext
  · change (s : ZMod (e*m))*d*A 0 1 = (A 0 1).val • (m : ZMod (e*m))
    rw [hsd,nsmul_eq_mul,ZMod.natCast_zmod_val]
    exact mul_comm _ _
  · change (s : ZMod (e*m))*e*(d*A 1 1) = (A 0 1).val • (0 : ZMod (e*m))
    rw [smul_zero]
    calc
      _ = ((e : ZMod (e*m))*((s : ZMod (e*m))*d))*A 1 1 := by ring
      _ = 0 := by rw [hsd,hem,zero_mul]

end VasiuICM
#print axioms VasiuICM.weightedMatrixTwo_columnFirst
#print axioms VasiuICM.weightedMatrixTwo_columnSecond

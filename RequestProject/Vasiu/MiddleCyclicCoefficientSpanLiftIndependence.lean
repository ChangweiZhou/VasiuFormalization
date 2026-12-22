import RequestProject.Vasiu.TwoGeneratorAdditiveSpanChange
import RequestProject.Vasiu.MiddleCyclicCoefficientLiftShift
import Mathlib.Data.Matrix.Basic

/-! Actual finite additive coefficient subgroup of the two original kernel
generators. Independence of representative lifts is proved by the explicit
shift, not by equality of the second generator. -/
namespace VasiuICM

def middleCyclicCoefficientSpan (e m s : ℕ) (a b : ℤ) :
    AddSubgroup (ZMod (e*m) × ZMod (e*m)) :=
  AddSubgroup.closure {middleCyclicCoefficientFirst e m, middleCyclicCoefficientSecond e m s a b}

theorem middleCyclicCoefficientSpan_lift_independent (e m s : ℕ) (a b a' b' : ℤ)
    (ha : (a : ZMod m) = (a' : ZMod m)) (hb : (b : ZMod m) = (b' : ZMod m)) :
    middleCyclicCoefficientSpan e m s a b = middleCyclicCoefficientSpan e m s a' b' := by
  obtain ⟨k,hk⟩ := middleCyclicCoefficientSecond_exists_shift e m s a b a' b' ha hb
  exact twoGeneratorAdditiveSpan_eq_of_shift _ _ _ ((s : ℤ)*k) hk

theorem middleCyclicCoefficientSpan_nat_lift_independent (e m s a b a' b' : ℕ)
    (ha : (a : ZMod m) = (a' : ZMod m)) (hb : (b : ZMod m) = (b' : ZMod m)) :
    middleCyclicCoefficientSpan e m s a b = middleCyclicCoefficientSpan e m s a' b' := by
  exact middleCyclicCoefficientSpan_lift_independent e m s a b a' b'
    (by simpa only [Int.cast_natCast] using! ha)
    (by simpa only [Int.cast_natCast] using! hb)

/-- The literal coefficient subgroup attached to the first column of the
middle matrix; m=3*d*N and s=3*N are retained, with no scalar cancellation. -/
def middleMatrixKernelCoefficientSpan (e d N : ℕ)
    (C : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N)))) :
    AddSubgroup (ZMod (e*(3*(d*N))) × ZMod (e*(3*(d*N)))) :=
  middleCyclicCoefficientSpan e (3*(d*N)) (3*N) (C 0 0).val (C 1 0).val

theorem middleMatrixKernelCoefficientSpan_eq_of_lifts (e d N : ℕ) [NeZero (3*(d*N))]
    (C : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N)))) (a b : ℤ)
    (ha : (a : ZMod (3*(d*N))) = C 0 0) (hb : (b : ZMod (3*(d*N))) = C 1 0) :
    middleCyclicCoefficientSpan e (3*(d*N)) (3*N) a b = middleMatrixKernelCoefficientSpan e d N C := by
  apply middleCyclicCoefficientSpan_lift_independent
  · simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using! ha
  · simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using! hb

end VasiuICM
#print axioms VasiuICM.middleCyclicCoefficientSpan_lift_independent
#print axioms VasiuICM.middleMatrixKernelCoefficientSpan_eq_of_lifts

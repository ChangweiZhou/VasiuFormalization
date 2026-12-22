import RequestProject.Vasiu.WeightedMatrixTwoFiniteImage
import RequestProject.Vasiu.MiddleCyclicCoefficientSpanLiftIndependence

/-! Connect the canonical middle-residue kernel generators to the image of
an ACTUAL full-level GL matrix reducing to that residue. This explicit full
lift is essential: arbitrary natural lifts need not be invertible. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex

theorem fullMiddleMatrixCoefficientSpan_eq_lifts (e m s : ℕ) [NeZero (e*m)]
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*m))) :
    fullMiddleMatrixCoefficientSpan e m s A =
      middleCyclicCoefficientSpan e m s (A.val 0 0).val (A.val 1 0).val := by
  simp only [fullMiddleMatrixCoefficientSpan,middleCyclicCoefficientSpan,
    middleCyclicCoefficientSecond,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem middleMatrixKernelCoefficientSpan_eq_fullLift_range (e d N : ℕ)
    [NeZero (3*(d*N))] [NeZero (e*(3*(d*N)))]
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
    (C : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N))))
    (hred : A.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C) :
    middleMatrixKernelCoefficientSpan e d N C =
      (pairAddHom (weightedMatrixTwo e d (3*N) A.val)).range := by
  have h0 : (((A.val 0 0).val : ℤ) : ZMod (3*(d*N))) = C 0 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N))) => M 0 0) hred
    simpa only [Matrix.map_apply,ZMod.castHom_apply,ZMod.cast_eq_val,Int.cast_natCast] using! hh
  have h1 : (((A.val 1 0).val : ℤ) : ZMod (3*(d*N))) = C 1 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N))) => M 1 0) hred
    simpa only [Matrix.map_apply,ZMod.castHom_apply,ZMod.cast_eq_val,Int.cast_natCast] using! hh
  calc
    _ = middleCyclicCoefficientSpan e (3*(d*N)) (3*N) (A.val 0 0).val (A.val 1 0).val :=
      (middleMatrixKernelCoefficientSpan_eq_of_lifts e d N C _ _ h0 h1).symm
    _ = fullMiddleMatrixCoefficientSpan e (3*(d*N)) (3*N) A :=
      (fullMiddleMatrixCoefficientSpan_eq_lifts e (3*(d*N)) (3*N) A).symm
    _ = _ := fullMiddleMatrixCoefficientSpan_eq_range e (3*(d*N)) (3*N) d (by ring) A

end VasiuICM
#print axioms VasiuICM.fullMiddleMatrixCoefficientSpan_eq_lifts
#print axioms VasiuICM.middleMatrixKernelCoefficientSpan_eq_fullLift_range

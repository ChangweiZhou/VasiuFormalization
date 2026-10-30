import RequestProject.Vasiu.MiddleMatrixKernelFullLiftImage

/-! The full-lift image formula with a literal original-index modulus m=s*d,
before choosing a numerical 3N expression or casting a stage algebra. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex

theorem middleCyclicCoefficientSpan_eq_fullLift_range (e m s d : ℕ)
    [NeZero m] [NeZero (e*m)] (hms : m=s*d)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*m)))
    (C : Matrix (Fin 2) (Fin 2) (ZMod m))
    (hred : A.val.map (ZMod.castHom (dvd_mul_left m e) (ZMod m)) = C) :
    middleCyclicCoefficientSpan e m s (C 0 0).val (C 1 0).val =
      (pairAddHom (weightedMatrixTwo e d s A.val)).range := by
  have h0 : (((A.val 0 0).val : ℤ) : ZMod m) = (((C 0 0).val : ℤ) : ZMod m) := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 0) hred
    simpa only [Matrix.map_apply,ZMod.castHom_apply,ZMod.cast_eq_val,Int.cast_natCast,
      ZMod.natCast_zmod_val] using hh
  have h1 : (((A.val 1 0).val : ℤ) : ZMod m) = (((C 1 0).val : ℤ) : ZMod m) := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 1 0) hred
    simpa only [Matrix.map_apply,ZMod.castHom_apply,ZMod.cast_eq_val,Int.cast_natCast,
      ZMod.natCast_zmod_val] using hh
  calc
    _ = middleCyclicCoefficientSpan e m s (A.val 0 0).val (A.val 1 0).val :=
      (middleCyclicCoefficientSpan_lift_independent e m s _ _ _ _ h0 h1).symm
    _ = fullMiddleMatrixCoefficientSpan e m s A :=
      (fullMiddleMatrixCoefficientSpan_eq_lifts e m s A).symm
    _ = _ := fullMiddleMatrixCoefficientSpan_eq_range e m s d hms A

end VasiuICM
#print axioms VasiuICM.middleCyclicCoefficientSpan_eq_fullLift_range

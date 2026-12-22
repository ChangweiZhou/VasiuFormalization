import RequestProject.Vasiu.ScalarPaddedCoefficientLiftIndependence

/-! Canonical reduced coefficients have the actual full weighted image;
only a GENUINE full-level GL residue is used, never a presumed invertible lift. -/
noncomputable section
namespace VasiuICM

theorem scalarPaddedCoefficientSpan_eq_fullLift_range
    (m n e d s : ℕ) [NeZero m] [NeZero n] [NeZero d]
    (hnm : n∣m) (hdn : d∣n)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (C : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hred : A.val.map (ZMod.castHom hnm (ZMod n)) = C) :
    scalarPaddedCoefficientSpan m e d s (C 0 0).val (C 1 0).val =
      (DrinfeldMatrixIndex.pairAddHom (weightedMatrixTwo e d s A.val)).range := by
  have hc (i : Fin 2) : (((A.val i 0).val:ℤ):ZMod n) = (((C i 0).val:ℤ):ZMod n) := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod n) => M i 0) hred
    simpa only [Matrix.map_apply,ZMod.castHom_apply,ZMod.cast_eq_val,
      Int.cast_natCast,ZMod.natCast_zmod_val] using hh
  have hd (i : Fin 2) : (((A.val i 0).val:ℤ):ZMod d) = (((C i 0).val:ℤ):ZMod d) := by
    have hh := congrArg (ZMod.castHom hdn (ZMod d)) (hc i)
    simpa only [map_intCast] using! hh
  rw [← scalarPaddedCoefficientSpan_full_matrix]
  exact (scalarPaddedCoefficientSpan_lift_independent m e d s _ _ _ _ (hd 0) (hd 1)).symm

end VasiuICM
#print axioms VasiuICM.scalarPaddedCoefficientSpan_eq_fullLift_range

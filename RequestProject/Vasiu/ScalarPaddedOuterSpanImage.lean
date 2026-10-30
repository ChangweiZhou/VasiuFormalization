import RequestProject.Vasiu.ScalarPaddedCoefficientFullLift
import RequestProject.Vasiu.MatrixPairImageTransport

noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex

theorem scalarPaddedCoefficientSpan_outer_image
    (m n e d s : ℕ) [NeZero m] [NeZero n] [NeZero d]
    (hnm : n∣m) (hdn : d∣n)
    (P F Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (C : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hred : F.val.map (ZMod.castHom hnm (ZMod n)) = C) :
    (scalarPaddedCoefficientSpan m e d s (C 0 0).val (C 1 0).val).map (pairAddHom P.val) =
      (pairAddHom (P.val*weightedMatrixTwo e d s F.val*Q.val)).range := by
  rw [scalarPaddedCoefficientSpan_eq_fullLift_range m n e d s hnm hdn F C hred,
    pairAddHom_range_map_left,pairAddHom_range_rightGL]

end VasiuICM
#print axioms VasiuICM.scalarPaddedCoefficientSpan_outer_image

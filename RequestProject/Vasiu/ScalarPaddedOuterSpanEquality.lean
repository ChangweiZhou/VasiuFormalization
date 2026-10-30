import RequestProject.Vasiu.ScalarPaddedOuterSpanImage
import RequestProject.Vasiu.OuterWeightedKernelMatrix
import RequestProject.Vasiu.EqualModulusMatrixImageTransport

/-! Total source/middle/target weighted equality gives equality of the
source-reindexed native kernel spans. Right target factors are removed only
from ranges, never from the ordered label matrices. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex

theorem scalarPaddedCoefficientSpan_outer_map_eq
    (m n m' n' e d b e' d' b' t : ℕ)
    [NeZero m] [NeZero n] [NeZero m'] [NeZero n'] [NeZero d] [NeZero d']
    (h : m=m') (hnm : n∣m) (hdn : d∣n) (hnm' : n'∣m') (hdn' : d'∣n')
    (P F Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (P' F' Q' : Matrix.GeneralLinearGroup (Fin 2) (ZMod m'))
    (C : Matrix (Fin 2) (Fin 2) (ZMod n)) (C' : Matrix (Fin 2) (Fin 2) (ZMod n'))
    (hred : F.val.map (ZMod.castHom hnm (ZMod n))=C)
    (hred' : F'.val.map (ZMod.castHom hnm' (ZMod n'))=C')
    (hW : ((b:ZMod m) • (P.val*weightedDiagonalTwo e*F.val*weightedDiagonalTwo d*Q.val)).map
      (ZMod.castHom (dvd_of_eq h.symm) (ZMod m')) =
      (b':ZMod m') • (P'.val*weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'*Q'.val)) :
    ((scalarPaddedCoefficientSpan m e d (b*t) (C 0 0).val (C 1 0).val).map
      (pairAddHom P.val)).map (equalModulusCoefficientMap h.symm) =
      (scalarPaddedCoefficientSpan m' e' d' (b'*t) (C' 0 0).val (C' 1 0).val).map
        (pairAddHom P'.val) := by
  rw [scalarPaddedCoefficientSpan_outer_image m n e d (b*t) hnm hdn P F Q C hred,
    scalarPaddedCoefficientSpan_outer_image m' n' e' d' (b'*t) hnm' hdn' P' F' Q' C' hred']
  apply pairAddHom_range_map_equalModulus h
  exact outerWeightedKernelMatrix_map_of_total (ZMod.castHom (dvd_of_eq h.symm) (ZMod m'))
    b e d b' e' d' t P.val F.val Q.val P'.val F'.val Q'.val hW

end VasiuICM
#print axioms VasiuICM.scalarPaddedCoefficientSpan_outer_map_eq

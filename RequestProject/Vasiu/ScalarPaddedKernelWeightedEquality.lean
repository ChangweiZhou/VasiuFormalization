import RequestProject.Vasiu.ScalarPaddedCoefficientFullLift
import RequestProject.Vasiu.ScalarWeightedMatrixMap
import RequestProject.Vasiu.NativeScalarPaddedEqualProductInput

noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex WeierstrassCubic
variable (e d b e' d' b' N : ℕ) (h : b*b*(e*d)=b'*b'*(e'*d'))
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (A' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
variable (C : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix (Fin 2) (Fin 2) (ZMod (3*(d'*N))))
variable (hred : A.val.map (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (ZMod (3*(d*N)))) = C)
variable (hred' : A'.val.map (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b')) (ZMod (3*(d'*N)))) = C')
variable (hW : ((b:ZMod (e*(3*(d*N))*(b*b))) • (weightedDiagonalTwo e*A.val*weightedDiagonalTwo d)).map
  (ZMod.castHom (dvd_of_eq (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h))) (ZMod (e'*(3*(d'*N))*(b'*b')))) =
  (b':ZMod (e'*(3*(d'*N))*(b'*b'))) • (weightedDiagonalTwo e'*A'.val*weightedDiagonalTwo d'))

include hred hred' hW in
theorem scalarPaddedCoefficientSpan_map_eq_of_weightedMatrix :
    (scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N) (C 0 0).val (C 1 0).val).map
      (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h))) =
      scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N) (C' 0 0).val (C' 1 0).val := by
  rw [scalarPaddedCoefficientSpan_eq_fullLift_range (e*(3*(d*N))*(b*b)) (3*(d*N)) e d (b*3*N)
      (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (dvd_mul_of_dvd_right (dvd_mul_right d N) 3) A C hred,
    scalarPaddedCoefficientSpan_eq_fullLift_range (e'*(3*(d'*N))*(b'*b')) (3*(d'*N)) e' d' (b'*3*N)
      (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b')) (dvd_mul_of_dvd_right (dvd_mul_right d' N) 3) A' C' hred']
  apply pairAddHom_range_map_equalModulus (scalarPaddedMiddle_level_eq (N:=N) h)
  simpa only [Nat.mul_assoc] using! weightedMatrixTwo_map_of_scalarWeighted_eq
    (ZMod.castHom (dvd_of_eq (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h))) (ZMod (e'*(3*(d'*N))*(b'*b'))))
    e d b e' d' b' (3*N) A.val A'.val hW

end VasiuICM
#print axioms VasiuICM.scalarPaddedCoefficientSpan_map_eq_of_weightedMatrix

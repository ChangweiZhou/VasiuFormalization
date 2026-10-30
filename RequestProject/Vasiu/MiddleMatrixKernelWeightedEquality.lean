import RequestProject.Vasiu.MiddleMatrixKernelFullLiftImage
import RequestProject.Vasiu.EqualModulusMatrixImageTransport
import RequestProject.Vasiu.NativeCyclicMiddleMatrixEqualProductInput

/-! A genuine common-full-level weighted matrix equality supplies the
transported finite kernel equality for two equal-product factorizations.
The two full GL residues and their actual lower reductions remain explicit;
no invertibility is assigned to a natural representative lift. -/
noncomputable section
namespace VasiuICM
open DrinfeldMatrixIndex WeierstrassCubic
variable (e d e' d' N : ℕ) (h : e*d=e'*d')
variable [NeZero (3*(d*N))] [NeZero (3*(d'*N))]
variable [NeZero (e*(3*(d*N)))] [NeZero (e'*(3*(d'*N)))]
variable (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
variable (A' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N)))))
variable (C : Matrix (Fin 2) (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix (Fin 2) (Fin 2) (ZMod (3*(d'*N))))
variable (hred : A.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C)
variable (hred' : A'.val.map (ZMod.castHom (dvd_mul_left (3*(d'*N)) e') (ZMod (3*(d'*N)))) = C')
variable (hW : (weightedDiagonalTwo e*A.val*weightedDiagonalTwo d).map
    (ZMod.castHom (dvd_of_eq (cyclicMiddleMatrix_level_eq (N := N) h).symm)
      (ZMod (e'*(3*(d'*N))))) = weightedDiagonalTwo e'*A'.val*weightedDiagonalTwo d')
include hred hred' hW in
theorem middleMatrixKernelCoefficientSpan_map_eq_of_weightedMatrix :
    (middleMatrixKernelCoefficientSpan e d N C).map
      (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq (N := N) h).symm) =
      middleMatrixKernelCoefficientSpan e' d' N C' := by
  rw [middleMatrixKernelCoefficientSpan_eq_fullLift_range e d N A C hred,
    middleMatrixKernelCoefficientSpan_eq_fullLift_range e' d' N A' C' hred']
  apply pairAddHom_range_map_equalModulus (cyclicMiddleMatrix_level_eq (N := N) h)
  exact weightedMatrixTwo_map_of_weighted_eq (cyclicMiddleMatrix_level_eq (N := N) h)
    e d e' d' (3*N) A.val A'.val hW

end VasiuICM
#print axioms VasiuICM.middleMatrixKernelCoefficientSpan_map_eq_of_weightedMatrix

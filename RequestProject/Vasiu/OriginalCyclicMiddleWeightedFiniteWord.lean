import RequestProject.Vasiu.OriginalCyclicMiddlePrescribedPoint
import RequestProject.Vasiu.OriginalCyclicMiddleFinitePoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite middle-matrix points on the SAME original prescribed source
algebra. Its native curve, original marking, full basis and unit are produced;
no auxiliary model or original-source replacement is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance middleWordSourceNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance middleWordSourceGroundAlgebra : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (hj : j.val = e*(3*(d*N))) (h : e*d=e'*d')
variable {k k' : UnitDrinfeldLevel R}
variable (E : OriginalPrescribedDrinfeldAlgebra R k) (E' : OriginalPrescribedDrinfeldAlgebra R k')
variable (hk : k.val=3*(d*N)) (hk' : k'.val=3*(d'*N))
variable (hthree : 3 ∣ k.val) (hthree' : 3 ∣ k'.val)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod k'.val))
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "CN2" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk'.symm) (ZMod (3*(d'*N)))) C'

variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N)))))
variable (hred : F.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C).val)
variable (hred' : F'.val.map (ZMod.castHom (dvd_mul_left (3*(d'*N)) e') (ZMod (3*(d'*N)))) = (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk'.symm) (ZMod (3*(d'*N)))) C').val)
variable (hW : (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d).map
    (ZMod.castHom (dvd_of_eq (cyclicMiddleMatrix_level_eq (N := N) h).symm)
      (ZMod (e'*(3*(d'*N))))) = weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d')
variable (hi : i.val=3*N) (Tgt : OriginalPrescribedDrinfeldAlgebra R i)
local notation "hj'" => hj.trans (cyclicMiddleMatrix_level_eq (N := N) h)
include hred hred' hW in
theorem originalCyclicMiddle_weighted_finiteWord_eq :
    (originalCyclicOutgoingMap R D e (d*N) he hj E hk ≫ originalStageMatrixMap R E hthree C) ≫
      originalCyclicOutgoingMap R E d N hd (hk.trans (Nat.mul_left_comm 3 d N)) Tgt hi =
    (originalCyclicOutgoingMap R D e' (d'*N) he' hj' E' hk' ≫ originalStageMatrixMap R E' hthree' C') ≫
      originalCyclicOutgoingMap R E' d' N hd' (hk'.trans (Nat.mul_left_comm 3 d' N)) Tgt hi := by
  exact (originalCyclicMiddle_finitePoint R D E e d N he hd hj hk hthree C Tgt hi).trans
    ((originalCyclicMiddle_weighted_prescribedPoint_eq R D e d e' d' N he hd he' hd' hj h
      CN CN2 F F' hred hred' hW hi Tgt).trans
      (originalCyclicMiddle_finitePoint R D E' e' d' N he' hd' hj' hk' hthree' C' Tgt hi).symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicMiddle_weighted_finiteWord_eq

import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedPrescribedPoint
import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap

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
local instance middleSourceNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance middleSourceGroundAlgebra : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (hj : j.val = e*(3*(d*N))) (h : e*d=e'*d')
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N)))))
variable (hred : F.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C.val)
variable (hred' : F'.val.map (ZMod.castHom (dvd_mul_left (3*(d'*N)) e') (ZMod (3*(d'*N)))) = C'.val)
variable (hW : (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d).map
    (ZMod.castHom (dvd_of_eq (cyclicMiddleMatrix_level_eq (N := N) h).symm)
      (ZMod (e'*(3*(d'*N))))) = weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d')
local notation "W" => originalStageNativeCurve R D
local notation "A" => originalStageNativeFirst R D
local notation "B" => originalStageNativeSecond R D
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) («hu» :=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  («W» :=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) («A» :=A) («B» :=B) («hb» :=hb)
variable (hi : i.val=3*N) (Tgt : OriginalPrescribedDrinfeldAlgebra R i)

include hred hred' hW in
theorem originalCyclicMiddle_weighted_prescribedPoint_eq :
    cyclicMiddleMatrixPrescribedPoint R W e d N he hd hu A B hb C hi Tgt =
      cyclicMiddleMatrixPrescribedPoint R W e' d' N he' hd' hu2 A B hb2 C' hi Tgt :=
  cyclicMiddleMatrixWeighted_prescribedPoint_eq R W e d e' d' N he hd he' hd' h hu A B hb
    C C' F F' hred hred' hW hi Tgt

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicMiddle_weighted_prescribedPoint_eq

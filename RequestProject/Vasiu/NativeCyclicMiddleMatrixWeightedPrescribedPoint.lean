import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedComparisonClassifier
import RequestProject.Vasiu.NativeCyclicMiddleMatrixPrescribedPoint
import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver

/-! Literal equality of the actual prescribed finite-level points produced
by two weighted factorizations, at their produced NEW coefficient maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (h : e*d = e'*d') (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (hu:=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (A:=A) (B:=B) (hb:=hb)
local notation "q2" => cyclicMiddleMatrixCompositeHom R0 W e' d' N he' hd' hu2 A B hb2 C'

variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N)))))
variable (hred : F.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C.val)
variable (hred' : F'.val.map (ZMod.castHom (dvd_mul_left (3*(d'*N)) e') (ZMod (3*(d'*N)))) = C'.val)
variable (hW : (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d).map
    (ZMod.castHom (dvd_of_eq (cyclicMiddleMatrix_level_eq (N := N) h).symm)
      (ZMod (e'*(3*(d'*N))))) = weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d')
local notation "hs" => middleMatrixKernelCoefficientSpan_map_eq_of_weightedMatrix
  e d e' d' N h F F' C.val C'.val hred hred' hW
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "K" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C'))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

local notation "c" => cyclicMiddleMatrixWeightedComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW
local notation "G" => projectiveCommGroupScheme W
local notation "M" => weightedDiagonalTwo e * F.val * weightedDiagonalTwo d
local notation "M2" => weightedDiagonalTwo e' * F'.val * weightedDiagonalTwo d'
local notation "ht2" => cyclicMiddleMatrixSource_generators_torsion W e' d' N he' A B hb2

variable {i : UnitDrinfeldLevel R0} (hi : i.val = 3*N)
variable (Tgt : OriginalPrescribedDrinfeldAlgebra R0 i)
local notation "L" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C
local notation "L2" => cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C'

include hred hred' hW in
theorem cyclicMiddleMatrixWeighted_prescribedPoint_eq :
    cyclicMiddleMatrixPrescribedPoint R0 W e d N he hd hu A B hb C hi Tgt =
      cyclicMiddleMatrixPrescribedPoint R0 W e' d' N he' hd' hu2 A B hb2 C' hi Tgt := by
  have hsrc := cyclicMiddleMatrixPrescribedPoint_spec R0 W e d N he hd hu A B hb C hi Tgt
  have htgt := cyclicMiddleMatrixPrescribedPoint_spec R0 W e' d' N he' hd' hu2 A B hb2 C' hi Tgt
  apply Tgt.points_ext_of_coefficientMap (OriginalMarkedFamily.classifierAlgHom R0 L).toRingHom
  · exact hsrc.1
  · rw [htgt.1, ← cyclicMiddleMatrixWeightedComparison_classifier R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW]
  · exact hsrc.2.1.trans ((cyclicMiddleMatrixWeightedComparison_projected_first R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW).trans htgt.2.1.symm)
  · exact hsrc.2.2.trans ((cyclicMiddleMatrixWeightedComparison_projected_second R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW).trans htgt.2.2.symm)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeighted_prescribedPoint_eq

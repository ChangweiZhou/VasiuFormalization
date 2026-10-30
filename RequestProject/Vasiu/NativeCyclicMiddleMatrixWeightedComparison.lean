import RequestProject.Vasiu.MiddleMatrixKernelWeightedEquality
import RequestProject.Vasiu.NativeCyclicMiddleMatrixVaryingSpanComparisonGroupIso

/-! Weighted full-level equality produces the actual native group comparison.
No kernel identification or ordered-label compatibility is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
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

def cyclicMiddleMatrixWeightedComparisonIso :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ≅
    (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C').family.carrier :=
  cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hs

local notation "c" => cyclicMiddleMatrixWeightedComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW

theorem cyclicMiddleMatrixWeightedComparisonIso_projection :
    (q).left ≫ (c).hom = (q2).left :=
  cyclicMiddleMatrixVaryingSpanComparisonIso_projection R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hs

theorem cyclicMiddleMatrixWeightedComparisonIso_inv_projection :
    (q2).left ≫ (c).inv = (q).left :=
  cyclicMiddleMatrixVaryingSpanComparisonIso_inv_projection R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hs

theorem cyclicMiddleMatrixWeightedComparisonIso_over :
    (c).hom ≫ (K).hom = (H).hom :=
  cyclicMiddleMatrixVaryingSpanComparisonIso_over R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hs

def cyclicMiddleMatrixWeightedComparisonGroupIso :
    Grp.mk (H).overObj ≅ Grp.mk (K).overObj :=
  cyclicMiddleMatrixVaryingSpanComparisonGroupIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hs

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_projection
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_inv_projection
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_over
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonGroupIso

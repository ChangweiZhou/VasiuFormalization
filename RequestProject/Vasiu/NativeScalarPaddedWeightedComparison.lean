import RequestProject.Vasiu.NativeScalarPaddedComparisonGroupIso
import RequestProject.Vasiu.ScalarPaddedKernelWeightedEquality

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d b e' d' b' N : ℕ)
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b) (he' : 2≤e') (hd' : 2≤d') (hb' : 2≤b')
variable (h : b*b*(e*d)=b'*b'*(e'*d'))
variable (hu : IsUnit ((e*(3*(d*N))*(b*b):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "M" => e*(3*(d*N))*(b*b)
local notation "M2" => e'*(3*(d'*N))*(b'*b')
local notation "hu2" => nativeScalarPadded_equalProduct_unit
  (e:=e) (d:=d) (b:=b) (e':=e') (d':=d') (b':=b') (N:=N) (h:=h) (hu:=hu)
local notation "hAB2" => nativeScalarPadded_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (b:=b) (e':=e') (d':=d') (b':=b') (N:=N)
  (h:=h) (A:=A) (B:=B) (hAB:=hAB)
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C
local notation "Q2" => nativeScalarPaddedMiddleHom R0 W e' d' N b' he' hd' hu2 A B hAB2 C'
local notation "K" => scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N)
  (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0))
local notation "K2" => scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N)
  (ZMod.val (Units.val C' 0 0)) (ZMod.val (Units.val C' 1 0))


variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
variable (hred : F.val.map (ZMod.castHom
  (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (ZMod (3*(d*N)))) = C.val)
variable (hred' : F'.val.map (ZMod.castHom
  (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b')) (ZMod (3*(d'*N)))) = C'.val)
variable (hW : ((b:ZMod (e*(3*(d*N))*(b*b))) •
    (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d)).map
  (ZMod.castHom (dvd_of_eq (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h)))
    (ZMod (e'*(3*(d'*N))*(b'*b')))) =
  (b':ZMod (e'*(3*(d'*N))*(b'*b'))) • (weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'))
local notation "hs" => scalarPaddedCoefficientSpan_map_eq_of_weightedMatrix
  e d b e' d' b' N h F F' (Units.val C) (Units.val C') hred hred' hW


def nativeScalarPaddedWeightedComparisonIso :=
  nativeScalarPaddedComparisonIso R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' hs

def nativeScalarPaddedWeightedComparisonGroupIso :=
  nativeScalarPaddedComparisonGroupIso R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' hs

local notation "c" => nativeScalarPaddedWeightedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' F F' hred hred' hW

theorem nativeScalarPaddedWeightedComparisonIso_projection : (Q).left ≫ (c).hom = (Q2).left :=
  nativeScalarPaddedComparisonIso_projection R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' hs

theorem nativeScalarPaddedWeightedComparisonGroupIso_hom_left :
    (nativeScalarPaddedWeightedComparisonGroupIso R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' F F' hred hred' hW).hom.hom.hom.left = (c).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedWeightedComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedWeightedComparisonIso_projection

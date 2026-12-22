import RequestProject.Vasiu.NativeScalarPaddedReindexedComparisonGroupIso
import RequestProject.Vasiu.ScalarPaddedOuterSpanEquality
import RequestProject.Vasiu.EpiMutualFactorizationIso
import RequestProject.Vasiu.EqualModulusCoefficientSubgroupTransport
import RequestProject.Vasiu.NativeFullBasisMatrixIndexHom
import RequestProject.Vasiu.DrinfeldMatrixPairAddHom
import RequestProject.Vasiu.NativeScalarPaddedEqualProductInput

/-! Scalar-balanced span inclusion produces an actual factorization of
padded native quotients; the second basis and unit are transported from
one original source, rather than supplied independently. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory NeronModelInfra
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
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (P' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
local notation "G" => projectiveCommGroupScheme W
local notation "AP" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) A B (Units.val P)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) A B (Units.val P)
local notation "AP2" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) A B (Units.val P')
local notation "BP2" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) A B (Units.val P')
local notation "hM" => nativeScalarPadded_upper_bound e d N b he
local notation "hM2" => nativeScalarPadded_upper_bound e' d' N b' he'
local notation "hBP" => nativeFullBasis_matrix_basis W M hM A B hAB P
local notation "hBP2" => nativeFullBasis_matrix_basis W M2 hM2 A B hAB2 P'
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu AP BP hBP C
local notation "Q2" => nativeScalarPaddedMiddleHom R0 W e' d' N b' he' hd' hu2 AP2 BP2 hBP2 C'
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
variable (T : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (T' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
variable (hW : ((b:ZMod (e*(3*(d*N))*(b*b))) •
    (P.val*weightedDiagonalTwo e*F.val*weightedDiagonalTwo d*T.val)).map
  (ZMod.castHom (dvd_of_eq (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h)))
    (ZMod (e'*(3*(d'*N))*(b'*b')))) =
  (b':ZMod (e'*(3*(d'*N))*(b'*b'))) • (P'.val*weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'*T'.val))

include hred hred' hW in
theorem nativeScalarPaddedOuterWeighted_span :
    ((K).map (DrinfeldMatrixIndex.pairAddHom P.val)).map
      (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq h))) =
      (K2).map (DrinfeldMatrixIndex.pairAddHom P'.val) := by
  simpa only [Nat.mul_assoc] using! scalarPaddedCoefficientSpan_outer_map_eq
    M (3*(d*N)) M2 (3*(d'*N)) e d b e' d' b' (3*N)
    (scalarPaddedMiddle_level_eq h)
    (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b))
    (dvd_mul_of_dvd_right (dvd_mul_right d N) 3)
    (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b'))
    (dvd_mul_of_dvd_right (dvd_mul_right d' N) 3)
    P F T P' F' T' C.val C'.val hred hred' hW

local notation "hs" => nativeScalarPaddedOuterWeighted_span e d b e' d' b' N h C C' P P' F F' hred hred' T T' hW

def nativeScalarPaddedOuterWeightedComparisonIso :=
  nativeScalarPaddedReindexedComparisonIso R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' P P' hs

def nativeScalarPaddedOuterWeightedComparisonGroupIso :=
  nativeScalarPaddedReindexedComparisonGroupIso R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' P P' hs

local notation "c" => nativeScalarPaddedOuterWeightedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' P P' F F' hred hred' T T' hW

theorem nativeScalarPaddedOuterWeightedComparisonIso_projection : (Q).left ≫ (c).hom = (Q2).left :=
  nativeScalarPaddedReindexedComparisonIso_projection R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' P P' hs

theorem nativeScalarPaddedOuterWeightedComparisonGroupIso_hom_left :
    (nativeScalarPaddedOuterWeightedComparisonGroupIso R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' P P' F F' hred hred' T T' hW).hom.hom.hom.left = (c).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeighted_span
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeightedComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeightedComparisonIso_projection

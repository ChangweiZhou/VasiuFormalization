import RequestProject.Vasiu.NativeScalarPaddedOuterWeightedComparison
import RequestProject.Vasiu.NativeScalarPaddedOuterMarkedImages
import RequestProject.Vasiu.EqualModulusMatrixSectionReadback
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
local notation "hu0" => nativeScalarPadded_level_unit (R:=R) (e*(3*(d*N))) b hu
local notation "h0" => nativeScalarPadded_reduced_basis W (e*(3*(d*N))) b
  (nativeScalarPaddedMiddle_level_bound e d N he) hu AP BP hBP
local notation "hu02" => nativeScalarPadded_level_unit (R:=R) (e'*(3*(d'*N))) b' hu2
local notation "h02" => nativeScalarPadded_reduced_basis W (e'*(3*(d'*N))) b'
  (nativeScalarPaddedMiddle_level_bound e' d' N he') hu2 AP2 BP2 hBP2
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0
  (nativeScalarPaddedReducedSection W b AP) (nativeScalarPaddedReducedSection W b BP) h0 C
local notation "J2" => cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu02
  (nativeScalarPaddedReducedSection W b' AP2) (nativeScalarPaddedReducedSection W b' BP2) h02 C'
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family J)
local notation "H2" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family J2)

local notation "c" => nativeScalarPaddedOuterWeightedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' P P' F F' hred hred' T T' hW
local notation "SM" => ((b:ZMod (e*(3*(d*N))*(b*b))) •
  (Units.val P * weightedDiagonalTwo e * Units.val F * weightedDiagonalTwo d * Units.val T))
local notation "SM2" => ((b':ZMod (e'*(3*(d'*N))*(b'*b'))) •
  (Units.val P' * weightedDiagonalTwo e' * Units.val F' * weightedDiagonalTwo d' * Units.val T'))
local notation "A0" => nativeScalarPaddedReducedSection W b AP
local notation "B0" => nativeScalarPaddedReducedSection W b BP
local notation "A02" => nativeScalarPaddedReducedSection W b' AP2
local notation "B02" => nativeScalarPaddedReducedSection W b' BP2
local notation "U" => cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu0 A0 B0 h0 C
local notation "V" => cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu0 A0 B0 h0 C
local notation "U2" => cyclicMiddleMatrixHigherFirst R0 W e' d' N he' hd' hu02 A02 B02 h02 C'
local notation "V2" => cyclicMiddleMatrixHigherSecond R0 W e' d' N he' hd' hu02 A02 B02 h02 C'
local notation "T3" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 3 (d*N)) e) (b*b)) (ZMod 3)) T
local notation "T32" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 3 (d'*N)) e') (b'*b')) (ZMod 3)) T'
local notation "JT" => OriginalMarkedFamily.matrix J T3
local notation "JT2" => OriginalMarkedFamily.matrix J2 T32

theorem nativeScalarPaddedOuterWeightedComparisonIso_higher_first :
    ((H).matrixFirstSection (𝟙 _) U V T.val).val ≫ (c).hom = ((H2).matrixFirstSection (𝟙 _) U2 V2 T'.val).val := by
  have hcol : (G).matrixFirstSection (𝟙 _) A B SM = (G).matrixFirstSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixFirstSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedOuterHigherFirst_eq_image R0 W e d N b he hd hu A B hAB C P F hred T.val,
    nativeScalarPaddedOuterHigherFirst_eq_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' P' F' hred' T'.val,hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedOuterWeightedComparisonIso_projection]

theorem nativeScalarPaddedOuterWeightedComparisonIso_higher_second :
    ((H).matrixSecondSection (𝟙 _) U V T.val).val ≫ (c).hom = ((H2).matrixSecondSection (𝟙 _) U2 V2 T'.val).val := by
  have hcol : (G).matrixSecondSection (𝟙 _) A B SM = (G).matrixSecondSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixSecondSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedOuterHigherSecond_eq_image R0 W e d N b he hd hu A B hAB C P F hred T.val,
    nativeScalarPaddedOuterHigherSecond_eq_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' P' F' hred' T'.val,hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedOuterWeightedComparisonIso_projection]

theorem nativeScalarPaddedOuterWeightedComparisonIso_marked_first :
    ((JT).first).val ≫ (c).hom = ((JT2).first).val := by
  have hcol : (G).matrixFirstSection (𝟙 _) A B SM = (G).matrixFirstSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixFirstSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedOuterMarkedFirst_eq_image R0 W e d N b he hd hu A B hAB C P F hred T,
    nativeScalarPaddedOuterMarkedFirst_eq_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' P' F' hred' T',hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedOuterWeightedComparisonIso_projection]

theorem nativeScalarPaddedOuterWeightedComparisonIso_marked_second :
    ((JT).second).val ≫ (c).hom = ((JT2).second).val := by
  have hcol : (G).matrixSecondSection (𝟙 _) A B SM = (G).matrixSecondSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixSecondSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedOuterMarkedSecond_eq_image R0 W e d N b he hd hu A B hAB C P F hred T,
    nativeScalarPaddedOuterMarkedSecond_eq_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' P' F' hred' T',hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedOuterWeightedComparisonIso_projection]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeightedComparisonIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeightedComparisonIso_higher_second
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeightedComparisonIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterWeightedComparisonIso_marked_second

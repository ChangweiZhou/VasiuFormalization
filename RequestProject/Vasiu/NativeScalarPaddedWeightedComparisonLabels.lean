import RequestProject.Vasiu.NativeScalarPaddedWeightedComparison
import RequestProject.Vasiu.NativeScalarPaddedScalarWeightedImages
import RequestProject.Vasiu.EqualModulusMatrixSectionReadback

/-! Actual scalar-balanced comparison preserves BOTH ordered higher labels
and BOTH marked sections. Kernel equality alone is not used for these claims. -/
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


local notation "c" => nativeScalarPaddedWeightedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' F F' hred hred' hW
local notation "G" => projectiveCommGroupScheme W
local notation "hu0" => nativeScalarPadded_level_unit (R:=R) (e*(3*(d*N))) b hu
local notation "h0" => nativeScalarPadded_reduced_basis W (e*(3*(d*N))) b
  (nativeScalarPaddedMiddle_level_bound e d N he) hu A B hAB
local notation "hu02" => nativeScalarPadded_level_unit (R:=R) (e'*(3*(d'*N))) b' hu2
local notation "h02" => nativeScalarPadded_reduced_basis W (e'*(3*(d'*N))) b'
  (nativeScalarPaddedMiddle_level_bound e' d' N he') hu2 A B hAB2
local notation "A0" => nativeScalarPaddedReducedSection W b A
local notation "B0" => nativeScalarPaddedReducedSection W b B
local notation "A02" => nativeScalarPaddedReducedSection W b' A
local notation "B02" => nativeScalarPaddedReducedSection W b' B
local notation "SM" => ((b:ZMod (e*(3*(d*N))*(b*b))) •
  (weightedDiagonalTwo e * Units.val F * weightedDiagonalTwo d))
local notation "SM2" => ((b':ZMod (e'*(3*(d'*N))*(b'*b'))) •
  (weightedDiagonalTwo e' * Units.val F' * weightedDiagonalTwo d'))
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0 A0 B0 h0 C
local notation "J2" => cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu02 A02 B02 h02 C'

theorem nativeScalarPaddedWeightedComparisonIso_higher_first :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu0 A0 B0 h0 C).val ≫ (c).hom = (cyclicMiddleMatrixHigherFirst R0 W e' d' N he' hd' hu02 A02 B02 h02 C').val := by
  have hcol : (G).matrixFirstSection (𝟙 _) A B SM = (G).matrixFirstSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixFirstSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedHigherFirst_eq_scalarWeighted_image R0 W e d N b he hd hu A B hAB C F hred,
    nativeScalarPaddedHigherFirst_eq_scalarWeighted_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' F' hred',hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedWeightedComparisonIso_projection]

theorem nativeScalarPaddedWeightedComparisonIso_higher_second :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu0 A0 B0 h0 C).val ≫ (c).hom = (cyclicMiddleMatrixHigherSecond R0 W e' d' N he' hd' hu02 A02 B02 h02 C').val := by
  have hcol : (G).matrixSecondSection (𝟙 _) A B SM = (G).matrixSecondSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixSecondSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedHigherSecond_eq_scalarWeighted_image R0 W e d N b he hd hu A B hAB C F hred,
    nativeScalarPaddedHigherSecond_eq_scalarWeighted_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' F' hred',hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedWeightedComparisonIso_projection]

theorem nativeScalarPaddedWeightedComparisonIso_marked_first :
    (J).first.val ≫ (c).hom = (J2).first.val := by
  have hcol : (G).matrixFirstSection (𝟙 _) A B SM = (G).matrixFirstSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixFirstSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedMarkedFirst_eq_scalarWeighted_image R0 W e d N b he hd hu A B hAB C F hred,
    nativeScalarPaddedMarkedFirst_eq_scalarWeighted_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' F' hred',hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedWeightedComparisonIso_projection]

theorem nativeScalarPaddedWeightedComparisonIso_marked_second :
    (J).second.val ≫ (c).hom = (J2).second.val := by
  have hcol : (G).matrixSecondSection (𝟙 _) A B SM = (G).matrixSecondSection (𝟙 _) A B SM2 := by
    have hh := (G).matrixSecondSection_equalModulus (𝟙 _) (scalarPaddedMiddle_level_eq (N:=N) h) A B SM
    rw [hW] at hh
    exact hh.symm
  rw [nativeScalarPaddedMarkedSecond_eq_scalarWeighted_image R0 W e d N b he hd hu A B hAB C F hred,
    nativeScalarPaddedMarkedSecond_eq_scalarWeighted_image R0 W e' d' N b' he' hd' hu2 A B hAB2 C' F' hred',hcol]
  change (schemeHomOverToOverHom _ ≫ Q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ Q2).left
  simp only [Over.comp_left,Category.assoc,nativeScalarPaddedWeightedComparisonIso_projection]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedWeightedComparisonIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedWeightedComparisonIso_higher_second
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedWeightedComparisonIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedWeightedComparisonIso_marked_second

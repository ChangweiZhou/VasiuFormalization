import RequestProject.Vasiu.NativeScalarPaddedOuterHigherImages
import RequestProject.Vasiu.DrinfeldMatrixLowerReduction
import RequestProject.Vasiu.NativeFullBasisMatrixIndexHom
import RequestProject.Vasiu.DrinfeldMatrixSectionNatScalar
import RequestProject.Vasiu.NativeScalarPaddedIndexReadbacks

/-! Exact scalar-weighted image formulas for both ordered higher labels
and both marked level-three sections of the actual padded quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b)
local notation "L" => e*(3*(d*N))
variable (hu : IsUnit ((e*(3*(d*N))*(b*b) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "G" => projectiveCommGroupScheme W
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
local notation "AP" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) A B (Units.val P)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) A B (Units.val P)
local notation "hBP" => nativeFullBasis_matrix_basis W (e*(3*(d*N))*(b*b))
  (nativeScalarPadded_upper_bound e d N b he) A B hAB P
local notation "A0" => nativeScalarPaddedReducedSection W b AP
local notation "B0" => nativeScalarPaddedReducedSection W b BP
local notation "hL" => nativeScalarPaddedMiddle_level_bound e d N he
local notation "hu0" => nativeScalarPadded_level_unit (R:=R) L b hu
local notation "hub" => nativeScalarPadded_scalar_unit (R:=R) L b hu
local notation "h0" => nativeScalarPadded_reduced_basis W L b hL hu AP BP hBP
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0 A0 B0 h0 C
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu0 A0 B0 h0 C


local notation "M" => e*(3*(d*N))*(b*b)
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu AP BP hBP C
variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (hred : F.val.map
  (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (ZMod (3*(d*N)))) = C.val)
local notation "F0" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right L (b*b)) (ZMod L)) F
local notation "WM" => weightedDiagonalTwo e * Units.val F * weightedDiagonalTwo d
local notation "ht0" => nativeFullBasis_generators_torsion W L hL A0 B0 h0

local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (J))
local notation "SM" => ((b : ZMod (e*(3*(d*N))*(b*b))) •
  (weightedDiagonalTwo e * Units.val F * weightedDiagonalTwo d))
local notation "htM" => nativeFullBasis_generators_torsion W M
  (nativeScalarPadded_upper_bound e d N b he) A B hAB

variable (T : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
local notation "U" => cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu0 A0 B0 h0 C
local notation "V" => cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu0 A0 B0 h0 C
local notation "TM" => ((b : ZMod (e*(3*(d*N))*(b*b))) •
  (Units.val P * weightedDiagonalTwo e * Units.val F * weightedDiagonalTwo d * Units.val T))
local notation "htP" => nativeFullBasis_generators_torsion W M
  (nativeScalarPadded_upper_bound e d N b he) AP BP hBP

local notation "T3" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 3 (d*N)) e) (b*b)) (ZMod 3)) T
local notation "JT" => OriginalMarkedFamily.matrix J T3

include hred in
theorem nativeScalarPaddedOuterMarkedFirst_eq_image :
    (JT).first = (G).cyclicImageFirst H Q
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N ((G).matrixFirstSection (𝟙 _) A B TM)) := by
  have ht := (J).basis.generators_pow_eq_one H (𝟙 _) (by decide : 2≤(3:ℕ))
  have hU : (schemeHomOverToOverHom ((H).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N U))^3=1 := by
    rw [cyclicMiddleMatrixHigher_lower_first]; exact ht.1
  have hV : (schemeHomOverToOverHom ((H).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N V))^3=1 := by
    rw [cyclicMiddleMatrixHigher_lower_second]; exact ht.2
  have hl := (H).matrixFirstSection_lower_reduction (𝟙 _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 3 (d*N)) e) (b*b)) U V N hU hV T.val
  rw [cyclicMiddleMatrixHigher_lower_first,cyclicMiddleMatrixHigher_lower_second] at hl
  change (H).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N ((H).matrixFirstSection (𝟙 _) U V T.val) = (JT).first at hl
  rw [← hl]
  rw [nativeScalarPaddedOuterHigherFirst_eq_image R0 W e d N b he hd hu A B hAB C P F hred T.val,
    (G).cyclicImageFirst_nsmul]

include hred in
theorem nativeScalarPaddedOuterMarkedSecond_eq_image :
    (JT).second = (G).cyclicImageFirst H Q
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N ((G).matrixSecondSection (𝟙 _) A B TM)) := by
  have ht := (J).basis.generators_pow_eq_one H (𝟙 _) (by decide : 2≤(3:ℕ))
  have hU : (schemeHomOverToOverHom ((H).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N U))^3=1 := by
    rw [cyclicMiddleMatrixHigher_lower_first]; exact ht.1
  have hV : (schemeHomOverToOverHom ((H).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N V))^3=1 := by
    rw [cyclicMiddleMatrixHigher_lower_second]; exact ht.2
  have hl := (H).matrixSecondSection_lower_reduction (𝟙 _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 3 (d*N)) e) (b*b)) U V N hU hV T.val
  rw [cyclicMiddleMatrixHigher_lower_first,cyclicMiddleMatrixHigher_lower_second] at hl
  change (H).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N ((H).matrixSecondSection (𝟙 _) U V T.val) = (JT).second at hl
  rw [← hl]
  rw [nativeScalarPaddedOuterHigherSecond_eq_image R0 W e d N b he hd hu A B hAB C P F hred T.val,
    (G).cyclicImageFirst_nsmul]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterMarkedFirst_eq_image
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedOuterMarkedSecond_eq_image

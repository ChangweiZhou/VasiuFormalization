import RequestProject.Vasiu.NativeScalarPaddedHigherImages
import RequestProject.Vasiu.DrinfeldMatrixSectionNatScalar
import RequestProject.Vasiu.NativeScalarPaddedIndexReadbacks

/-! Exact scalar-weighted image formulas for both ordered higher labels
and both marked level-three sections of the actual padded quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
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
local notation "A0" => nativeScalarPaddedReducedSection W b A
local notation "B0" => nativeScalarPaddedReducedSection W b B
local notation "hL" => nativeScalarPaddedMiddle_level_bound e d N he
local notation "hu0" => nativeScalarPadded_level_unit (R:=R) L b hu
local notation "hub" => nativeScalarPadded_scalar_unit (R:=R) L b hu
local notation "h0" => nativeScalarPadded_reduced_basis W L b hL hu A B hAB
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0 A0 B0 h0 C
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu0 A0 B0 h0 C


local notation "M" => e*(3*(d*N))*(b*b)
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C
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

include hred in
theorem nativeScalarPaddedHigherFirst_eq_scalarWeighted_image :
    cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu0 A0 B0 h0 C =
      (G).cyclicImageFirst (H) Q ((G).matrixFirstSection (𝟙 _) A B SM) := by
  apply Subtype.ext
  change _ = ((G).matrixFirstSection (𝟙 _) A B SM).val ≫ (Q).left
  rw [(G).matrixFirstSection_nat_scalar (𝟙 _) A B (htM).1 (htM).2]
  exact nativeScalarPaddedHigherFirst_eq_nsmul_image R0 W e d N b he hd hu A B hAB C F hred

include hred in
theorem nativeScalarPaddedHigherSecond_eq_scalarWeighted_image :
    cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu0 A0 B0 h0 C =
      (G).cyclicImageFirst (H) Q ((G).matrixSecondSection (𝟙 _) A B SM) := by
  apply Subtype.ext
  change _ = ((G).matrixSecondSection (𝟙 _) A B SM).val ≫ (Q).left
  rw [(G).matrixSecondSection_nat_scalar (𝟙 _) A B (htM).1 (htM).2]
  exact nativeScalarPaddedHigherSecond_eq_nsmul_image R0 W e d N b he hd hu A B hAB C F hred

include hred in
theorem nativeScalarPaddedMarkedFirst_eq_scalarWeighted_image :
    (J).first = (G).cyclicImageFirst (H) Q
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N ((G).matrixFirstSection (𝟙 _) A B SM)) := by
  rw [← cyclicMiddleMatrixHigher_lower_first,
    nativeScalarPaddedHigherFirst_eq_scalarWeighted_image R0 W e d N b he hd hu A B hAB C F hred,
    (G).cyclicImageFirst_nsmul]

include hred in
theorem nativeScalarPaddedMarkedSecond_eq_scalarWeighted_image :
    (J).second = (G).cyclicImageFirst (H) Q
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N ((G).matrixSecondSection (𝟙 _) A B SM)) := by
  rw [← cyclicMiddleMatrixHigher_lower_second,
    nativeScalarPaddedHigherSecond_eq_scalarWeighted_image R0 W e d N b he hd hu A B hAB C F hred,
    (G).cyclicImageFirst_nsmul]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedHigherFirst_eq_scalarWeighted_image
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedHigherSecond_eq_scalarWeighted_image
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMarkedFirst_eq_scalarWeighted_image
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMarkedSecond_eq_scalarWeighted_image

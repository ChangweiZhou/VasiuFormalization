import RequestProject.Vasiu.NativeScalarPaddedMiddleGeometry
import RequestProject.Vasiu.NativeCyclicMiddleMatrixFullWeightedImages
import RequestProject.Vasiu.GeneralLinearResidueMapComposition
import RequestProject.Vasiu.DoubleWeightedMatrixRelation
import RequestProject.Vasiu.NativeFullBasisIndexHom

/-! Actual ordered higher labels under scalar padding. The reduced source
basis is [b²]A,[b²]B; [b]A is never treated as the reduced-level basis. -/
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

include hred in
theorem nativeScalarPadded_fullResidue_reduction :
    (F0).val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C.val := by
  have hh := congrArg Units.val (generalLinearResidueMap_comp
    (dvd_mul_left (3*(d*N)) e) (dvd_mul_right L (b*b))
    (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) F)
  exact hh.trans hred

include hred in
theorem nativeScalarPaddedHigherFirst_eq_nsmul_image :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu0 A0 B0 h0 C).val =
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
        ((G).matrixFirstSection (𝟙 _) A B WM)).val ≫ (Q).left := by
  have hr := nativeScalarPadded_fullResidue_reduction (e:=e) (d:=d) (N:=N) (b:=b) (F:=F) (C:=C) hred
  have hh := congrArg Subtype.val (cyclicMiddleMatrixHigherFirst_eq_fullWeighted_image
    R0 W e d N he hd hu0 A0 B0 h0 C F0 hr)
  change _ = ((G).matrixFirstSection (𝟙 _) A0 B0
    (weightedDiagonalTwo e * (F0).val * weightedDiagonalTwo d)).val ≫ (q).left at hh
  have hl := (G).matrixFirstSection_lower_reduction (𝟙 _) (dvd_mul_right L (b*b))
    A B (b*b) (ht0).1 (ht0).2 WM
  rw [weightedDiagonalTwo_double_map] at hl
  change (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b)
    ((G).matrixFirstSection (𝟙 _) A B WM) =
      (G).matrixFirstSection (𝟙 _) A0 B0 (weightedDiagonalTwo e * (F0).val * weightedDiagonalTwo d) at hl
  rw [← hl] at hh
  rw [hh,nativeScalarPaddedMiddleHom_left,(G).native_nsmul_val,(G).native_nsmul_val]
  simp only [(G).mulByN_mul,Category.assoc]

include hred in
theorem nativeScalarPaddedHigherSecond_eq_nsmul_image :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu0 A0 B0 h0 C).val =
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
        ((G).matrixSecondSection (𝟙 _) A B WM)).val ≫ (Q).left := by
  have hr := nativeScalarPadded_fullResidue_reduction (e:=e) (d:=d) (N:=N) (b:=b) (F:=F) (C:=C) hred
  have hh := congrArg Subtype.val (cyclicMiddleMatrixHigherSecond_eq_fullWeighted_image
    R0 W e d N he hd hu0 A0 B0 h0 C F0 hr)
  change _ = ((G).matrixSecondSection (𝟙 _) A0 B0
    (weightedDiagonalTwo e * (F0).val * weightedDiagonalTwo d)).val ≫ (q).left at hh
  have hl := (G).matrixSecondSection_lower_reduction (𝟙 _) (dvd_mul_right L (b*b))
    A B (b*b) (ht0).1 (ht0).2 WM
  rw [weightedDiagonalTwo_double_map] at hl
  change (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b)
    ((G).matrixSecondSection (𝟙 _) A B WM) =
      (G).matrixSecondSection (𝟙 _) A0 B0 (weightedDiagonalTwo e * (F0).val * weightedDiagonalTwo d) at hl
  rw [← hl] at hh
  rw [hh,nativeScalarPaddedMiddleHom_left,(G).native_nsmul_val,(G).native_nsmul_val]
  simp only [(G).mulByN_mul,Category.assoc]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedHigherFirst_eq_nsmul_image
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedHigherSecond_eq_nsmul_image

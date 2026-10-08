import RequestProject.Vasiu.WeierstrassCubicNormalizedChartData
import RequestProject.Vasiu.WeierstrassCubicAffinePairSwap

/-! # Literal normalized data for the four accepted addition charts -/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem clearedAdditionCoordinates_normalize_x {R : Type u} [CommRing R]
    (f : SecantPairRing W →+* R) (d q : SecantPairRing W) (δ : R)
    (hd : f d * δ = 1) :
    f (clearedAdditionCoordinates W d q 0) * δ ^ 3 =
      (f q * δ) ^ 2 + f (algebraMap A (SecantPairRing W) W.a₁) * (f q * δ) -
        f (algebraMap A (SecantPairRing W) W.a₂) -
        f (tangentPairLeft W (affineX W)) - f (tangentPairRight W (affineX W)) := by
  rw [clearedAdditionCoordinates_eq_polynomialTriple, clearedAdditionPolynomialTriple_map]
  exact clearedPolynomial_normalize_x _ _ _ _ _ _ _ _ _ hd

theorem clearedAdditionCoordinates_normalize_y {R : Type u} [CommRing R]
    (f : SecantPairRing W →+* R) (d q : SecantPairRing W) (δ : R)
    (hd : f d * δ = 1) :
    f (clearedAdditionCoordinates W d q 1) * δ ^ 3 =
      let a₁ := f (algebraMap A (SecantPairRing W) W.a₁);
      let a₂ := f (algebraMap A (SecantPairRing W) W.a₂);
      let a₃ := f (algebraMap A (SecantPairRing W) W.a₃);
      let x₁ := f (tangentPairLeft W (affineX W));
      let x₂ := f (tangentPairRight W (affineX W));
      let y₁ := f (tangentPairLeft W (affineY W));
      let m := f q * δ;
      let X := m ^ 2 + a₁ * m - a₂ - x₁ - x₂;
      -(m * (X - x₁) + y₁) - a₁ * X - a₃ := by
  rw [clearedAdditionCoordinates_eq_polynomialTriple, clearedAdditionPolynomialTriple_map]
  exact clearedPolynomial_normalize_y _ _ _ _ _ _ _ _ _ hd

private theorem secant_inverse_spec :
    algebraMap (SecantPairRing W) (SecantRing W) (secantDifference W) * secantInverse W = 1 :=
  IsLocalization.Away.mul_invSelf (S := SecantRing W) (secantDifference W)

private theorem tangent_inverse_spec :
    algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentDenominator W) *
      tangentNeighborhoodInverse W = 1 :=
  IsLocalization.Away.mul_invSelf (S := TangentNeighborhoodRing W) (tangentDenominator W)

theorem secantSumX_normalized :
    secantSumX W = algebraMap (SecantPairRing W) (SecantRing W)
      (clearedSecantCoordinates W 0) * secantInverse W ^ 3 := by
  symm
  have h := clearedAdditionCoordinates_normalize_x W
    (algebraMap (SecantPairRing W) (SecantRing W)) (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))
    (secantInverse W) (secant_inverse_spec W)
  simpa only [clearedSecantCoordinates, secantSumX, secantSlope,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WeierstrassCurve.map,
    secantBaseMap, secantLeft, secantRight, tangentPairLeft, tangentPairRight,
    RingHom.comp_apply, RingHom.map_sub (α := SecantPairRing W) (β := SecantRing W)
      (algebraMap (SecantPairRing W) (SecantRing W))] using h

theorem secantSumY_normalized :
    secantSumY W = algebraMap (SecantPairRing W) (SecantRing W)
      (clearedSecantCoordinates W 1) * secantInverse W ^ 3 := by
  symm
  have h := clearedAdditionCoordinates_normalize_y W
    (algebraMap (SecantPairRing W) (SecantRing W)) (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))
    (secantInverse W) (secant_inverse_spec W)
  simpa only [clearedSecantCoordinates, secantSumY, secantSlope,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.toAffine, WeierstrassCurve.map,
    secantBaseMap, secantLeft, secantRight, tangentPairLeft, tangentPairRight,
    RingHom.comp_apply, RingHom.map_sub (α := SecantPairRing W) (β := SecantRing W)
      (algebraMap (SecantPairRing W) (SecantRing W))] using h

theorem tangentNeighborhoodSumX_normalized :
    tangentNeighborhoodSumX W = algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)
      (clearedTangentCoordinates W 0) * tangentNeighborhoodInverse W ^ 3 := by
  symm
  have h := clearedAdditionCoordinates_normalize_x W
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))
    (tangentDenominator W) (tangentNumerator W)
    (tangentNeighborhoodInverse W) (tangent_inverse_spec W)
  simpa only [clearedTangentCoordinates, tangentNeighborhoodSumX, tangentNeighborhoodSlope,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WeierstrassCurve.map,
    tangentNeighborhoodBaseMap, tangentNeighborhoodLeft, tangentNeighborhoodRight,
    RingHom.comp_apply] using h

theorem tangentNeighborhoodSumY_normalized :
    tangentNeighborhoodSumY W = algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)
      (clearedTangentCoordinates W 1) * tangentNeighborhoodInverse W ^ 3 := by
  symm
  have h := clearedAdditionCoordinates_normalize_y W
    (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))
    (tangentDenominator W) (tangentNumerator W)
    (tangentNeighborhoodInverse W) (tangent_inverse_spec W)
  simpa only [clearedTangentCoordinates, tangentNeighborhoodSumY, tangentNeighborhoodSlope,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.toAffine, WeierstrassCurve.map,
    tangentNeighborhoodBaseMap, tangentNeighborhoodLeft, tangentNeighborhoodRight,
    RingHom.comp_apply] using h

private theorem inverse_cube {R : Type*} [CommRing R] (d δ : R) (h : d * δ = 1) :
    d ^ 3 * δ ^ 3 = 1 := by rw [← mul_pow, h, one_pow]

def secantNormalizedChart : NormalizedCubicChart W (secantBaseMap W)
    (fun i => algebraMap (SecantPairRing W) (SecantRing W) (clearedSecantCoordinates W i)) where
  isY := false
  hom := secantSumRingHom W
  inverse := secantInverse W ^ 3
  inverse_spec := by
    change algebraMap (SecantPairRing W) (SecantRing W) (secantDifference W ^ 3) *
      secantInverse W ^ 3 = 1
    rw [RingHom.map_pow (α := SecantPairRing W) (β := SecantRing W)
      (algebraMap (SecantPairRing W) (SecantRing W))]
    exact inverse_cube _ _ (secant_inverse_spec W)
  base_spec := secantSumRingHom_base W
  coord_spec i := by
    fin_cases i
    · exact (secantSumRingHom_X W).trans (secantSumX_normalized W)
    · exact (secantSumRingHom_Y W).trans (secantSumY_normalized W)
    · change (secantSumRingHom W) 1 =
        algebraMap (SecantPairRing W) (SecantRing W) (secantDifference W ^ 3) * secantInverse W ^ 3
      rw [map_one, RingHom.map_pow (α := SecantPairRing W) (β := SecantRing W)
      (algebraMap (SecantPairRing W) (SecantRing W))]
      exact (inverse_cube _ _ (secant_inverse_spec W)).symm

def tangentNormalizedChart : NormalizedCubicChart W (tangentNeighborhoodBaseMap W)
    (fun i => algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)
      (clearedTangentCoordinates W i)) where
  isY := false
  hom := tangentNeighborhoodSumRingHom W
  inverse := tangentNeighborhoodInverse W ^ 3
  inverse_spec := by
    change algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentDenominator W ^ 3) *
      tangentNeighborhoodInverse W ^ 3 = 1
    rw [RingHom.map_pow (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))]
    exact inverse_cube _ _ (tangent_inverse_spec W)
  base_spec := tangentNeighborhoodSumRingHom_base W
  coord_spec i := by
    fin_cases i
    · exact (tangentNeighborhoodSumRingHom_X W).trans (tangentNeighborhoodSumX_normalized W)
    · exact (tangentNeighborhoodSumRingHom_Y W).trans (tangentNeighborhoodSumY_normalized W)
    · change (tangentNeighborhoodSumRingHom W) 1 =
        algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) (tangentDenominator W ^ 3) *
          tangentNeighborhoodInverse W ^ 3
      rw [map_one, RingHom.map_pow (α := SecantPairRing W) (β := TangentNeighborhoodRing W)
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))]
      exact (inverse_cube _ _ (tangent_inverse_spec W)).symm

def clearedSecantYNormalizedChart : NormalizedCubicChart W (clearedSecantYBaseMap W)
    (fun i => algebraMap (SecantPairRing W) (ClearedSecantYRing W) (clearedSecantCoordinates W i)) where
  isY := true
  hom := clearedSecantYRingHom W
  inverse := IsLocalization.Away.invSelf (S := ClearedSecantYRing W) (clearedSecantCoordinates W 1)
  inverse_spec := IsLocalization.Away.mul_invSelf (S := ClearedSecantYRing W) (clearedSecantCoordinates W 1)
  base_spec := clearedSecantYRingHom_base W
  coord_spec i := by
    fin_cases i
    · exact clearedSecantYRingHom_U W
    · change (clearedSecantYRingHom W) 1 = _
      rw [map_one]
      exact (IsLocalization.Away.mul_invSelf (S := ClearedSecantYRing W) (clearedSecantCoordinates W 1)).symm
    · exact clearedSecantYRingHom_V W

def clearedTangentYNormalizedChart : NormalizedCubicChart W (clearedTangentYBaseMap W)
    (fun i => algebraMap (SecantPairRing W) (ClearedTangentYRing W) (clearedTangentCoordinates W i)) where
  isY := true
  hom := clearedTangentYRingHom W
  inverse := IsLocalization.Away.invSelf (S := ClearedTangentYRing W) (clearedTangentCoordinates W 1)
  inverse_spec := IsLocalization.Away.mul_invSelf (S := ClearedTangentYRing W) (clearedTangentCoordinates W 1)
  base_spec := clearedTangentYRingHom_base W
  coord_spec i := by
    fin_cases i
    · exact clearedTangentYRingHom_U W
    · change (clearedTangentYRingHom W) 1 = _
      rw [map_one]
      exact (IsLocalization.Away.mul_invSelf (S := ClearedTangentYRing W) (clearedTangentCoordinates W 1)).symm
    · exact clearedTangentYRingHom_V W

end VasiuICM.WeierstrassCubic

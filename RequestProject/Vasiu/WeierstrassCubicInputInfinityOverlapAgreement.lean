import RequestProject.Vasiu.WeierstrassCubicInputInfinityOverlap

/-! # Equality of the new and existing addition maps on D(vE)

Both sides are actual ring maps, and both projective morphisms use the same
original affine output inclusion. No field-valued or density argument is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

@[simp] theorem inputInfinityOverlapFromNew_base (a : A) :
    inputInfinityOverlapFromNew W (inputInfinityBaseMap W a) =
      inputInfinityOverlapBase W a := by
  change inputInfinityOverlapFromNew W
    (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
      (algebraMap A (InputInfinityPairRing W) a)) = _
  rw [inputInfinityOverlapFromNew_pair]
  rfl

theorem inputInfinityOverlapFromNew_sumX :
    inputInfinityOverlapFromNew W (inputInfinitySumX W) =
      (W.map (inputInfinityOverlapBase W)).toAffine.addX
        (inputInfinityOverlapU W * inputInfinityOverlapInvV W) (inputInfinityOverlapX W)
        (inputInfinityOverlapQ W * inputInfinityOverlapInvD W) := by
  simp only [inputInfinitySumX,
    RingHom.map_mul (α := InputInfinityRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromNew W), inputInfinityOverlapFromNew_pair,
    inputInfinityOverlapCoordinates_eq]
  apply InputInfinityAlgebra.normalize_secant_x
  · exact inputInfinityOverlapInvV_spec W
  · exact inputInfinityOverlapInvD_spec W
  · rw [← inputInfinityOverlapE_eq]
    exact inputInfinityOverlapInvE_spec W
  · rw [← inputInfinityOverlapE_eq]
    exact inputInfinityOverlap_relation W

theorem inputInfinityOverlapFromNew_sumY :
    inputInfinityOverlapFromNew W (inputInfinitySumY W) =
      (W.map (inputInfinityOverlapBase W)).toAffine.addY
        (inputInfinityOverlapU W * inputInfinityOverlapInvV W) (inputInfinityOverlapX W)
        (inputInfinityOverlapInvV W) (inputInfinityOverlapQ W * inputInfinityOverlapInvD W) := by
  simp only [inputInfinitySumY,
    RingHom.map_mul (α := InputInfinityRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromNew W), inputInfinityOverlapFromNew_pair,
    inputInfinityOverlapCoordinates_eq]
  apply InputInfinityAlgebra.normalize_secant_y
  · exact inputInfinityOverlapInvV_spec W
  · exact inputInfinityOverlapInvD_spec W
  · rw [← inputInfinityOverlapE_eq]
    exact inputInfinityOverlapInvE_spec W
  · rw [← inputInfinityOverlapE_eq]
    exact inputInfinityOverlap_relation W

theorem inputInfinityOverlapFromSecant_sumX :
    inputInfinityOverlapFromSecant W (secantSumX W) =
      (W.map (inputInfinityOverlapBase W)).toAffine.addX
        (inputInfinityOverlapU W * inputInfinityOverlapInvV W) (inputInfinityOverlapX W)
        (inputInfinityOverlapQ W * inputInfinityOverlapInvD W) := by
  change inputInfinityOverlapFromSecant W
    (secantSlope W ^ 2 + secantBaseMap W W.a₁ * secantSlope W -
      secantBaseMap W W.a₂ - secantLeft W (affineX W) - secantRight W (affineX W)) = _
  simp only [
    RingHom.map_add (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_sub (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_mul (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_pow (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    inputInfinityOverlapFromSecant_slope, inputInfinityOverlapFromSecant_base,
    inputInfinityOverlapFromSecant_left, inputInfinityOverlapFromSecant_right,
    inputInfinityOverlapFirst_X]
  rfl

theorem inputInfinityOverlapFromSecant_sumY :
    inputInfinityOverlapFromSecant W (secantSumY W) =
      (W.map (inputInfinityOverlapBase W)).toAffine.addY
        (inputInfinityOverlapU W * inputInfinityOverlapInvV W) (inputInfinityOverlapX W)
        (inputInfinityOverlapInvV W) (inputInfinityOverlapQ W * inputInfinityOverlapInvD W) := by
  change inputInfinityOverlapFromSecant W
    (-(secantSlope W * (secantSumX W - secantLeft W (affineX W)) +
      secantLeft W (affineY W)) - secantBaseMap W W.a₁ * secantSumX W -
      secantBaseMap W W.a₃) = _
  simp only [
    RingHom.map_add (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_sub (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_mul (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_neg (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    inputInfinityOverlapFromSecant_slope, inputInfinityOverlapFromSecant_base,
    inputInfinityOverlapFromSecant_left, inputInfinityOverlapFromSecant_right,
    inputInfinityOverlapFromSecant_sumX, inputInfinityOverlapFirst_X,
    inputInfinityOverlapFirst_Y]
  rfl

/-- Equality of the two actual addition coordinate-ring maps on D(vE). -/
theorem inputInfinityOverlap_sumRingHom :
    (inputInfinityOverlapFromNew W).comp (inputInfinitySumRingHom W) =
      (inputInfinityOverlapFromSecant W).comp (secantSumRingHom W) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change inputInfinityOverlapFromNew W
        (inputInfinitySumRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
          inputInfinityOverlapFromSecant W
            (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a))
      rw [inputInfinitySumRingHom_base, secantSumRingHom_base,
        inputInfinityOverlapFromNew_base, inputInfinityOverlapFromSecant_base]
    · change inputInfinityOverlapFromNew W (inputInfinitySumRingHom W (affineX W)) =
        inputInfinityOverlapFromSecant W (secantSumRingHom W (affineX W))
      rw [inputInfinitySumRingHom_X, secantSumRingHom_X,
        inputInfinityOverlapFromNew_sumX, inputInfinityOverlapFromSecant_sumX]
  · change inputInfinityOverlapFromNew W (inputInfinitySumRingHom W (affineY W)) =
      inputInfinityOverlapFromSecant W (secantSumRingHom W (affineY W))
    rw [inputInfinitySumRingHom_Y, secantSumRingHom_Y,
      inputInfinityOverlapFromNew_sumY, inputInfinityOverlapFromSecant_sumY]

def inputInfinityOverlapScheme : Scheme := Spec (CommRingCat.of (InputInfinityOverlapRing W))

def inputInfinityOverlapToNew : inputInfinityOverlapScheme W ⟶ inputInfinityScheme W :=
  Spec.map (CommRingCat.ofHom (inputInfinityOverlapFromNew W))

def inputInfinityOverlapToSecant : inputInfinityOverlapScheme W ⟶ secantScheme W :=
  Spec.map (CommRingCat.ofHom (inputInfinityOverlapFromSecant W))

def inputInfinityOverlapToAffine : inputInfinityOverlapScheme W ⟶
    Spec (CommRingCat.of (SecantPairRing W)) :=
  Spec.map (CommRingCat.ofHom (inputInfinityOverlapPair W))

theorem inputInfinityOverlapToSecant_affine :
    inputInfinityOverlapToSecant W ≫
      Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W))) =
        inputInfinityOverlapToAffine W := by
  simp only [inputInfinityOverlapToSecant, inputInfinityOverlapToAffine, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact inputInfinityOverlapFromSecant_pair W

/-- Equality of actual morphisms into the original projective cubic. -/
theorem inputInfinityOverlap_secant_sum :
    inputInfinityOverlapToNew W ≫ inputInfinitySum W =
      inputInfinityOverlapToSecant W ≫ secantSum W := by
  simp only [inputInfinityOverlapToNew, inputInfinityOverlapToSecant,
    inputInfinitySum, secantSum, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((inputInfinityOverlapFromNew W).comp (inputInfinitySumRingHom W))) ≫
        affineChartInclusion W =
    Spec.map (CommRingCat.ofHom
      ((inputInfinityOverlapFromSecant W).comp (secantSumRingHom W))) ≫
        affineChartInclusion W
  rw [inputInfinityOverlap_sumRingHom]

/-- Agreement with the checked addition on the complete affine-input pair. -/
theorem inputInfinityOverlap_affinePairSum [W.IsElliptic] :
    inputInfinityOverlapToNew W ≫ inputInfinitySum W =
      inputInfinityOverlapToAffine W ≫ affinePairSum W := by
  have hsec : Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (SecantRing W))) ≫ affinePairSum W = secantSum W :=
    affinePairSum_secant W
  rw [← inputInfinityOverlapToSecant_affine, Category.assoc, hsec]
  exact inputInfinityOverlap_secant_sum W

@[reassoc] theorem inputInfinityOverlap_sum_over :
    inputInfinityOverlapToNew W ≫ inputInfinitySum W ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (inputInfinityOverlapBase W)) := by
  simp only [inputInfinityOverlapToNew, inputInfinitySum, Category.assoc,
    affineChartInclusion_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change inputInfinityOverlapFromNew W
    (inputInfinitySumRingHom W (algebraMap A (AffineCoordinateRing W) a)) = _
  rw [inputInfinitySumRingHom_base, inputInfinityOverlapFromNew_base]
  rfl

end VasiuICM.WeierstrassCubic

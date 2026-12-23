import RequestProject.Vasiu.WeierstrassCubicGlobalAddition

/-! # The actual mixed-input addition is the second point on origin × affine -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)
variable {R : Type u} [CommRing R] (f : InputInfinityPairRing W →+* R)
variable (hu : f (inputInfinityPairLeft W (affineU W)) = 0)
variable (hv : f (inputInfinityPairLeft W (affineV W)) = 0)

private def originMixedLift : InputInfinityRing W →+* R :=
  Localization.awayLift f (inputInfinityDenominator W) (by
    rw [inputInfinityDenominator_map_eq_one W f hu hv]
    exact isUnit_one)

private theorem originMixedLift_pair (r : InputInfinityPairRing W) :
    originMixedLift W f hu hv (algebraMap (InputInfinityPairRing W) (InputInfinityRing W) r) = f r :=
  IsLocalization.Away.lift_eq (inputInfinityDenominator W)
    (by rw [inputInfinityDenominator_map_eq_one W f hu hv]; exact isUnit_one) r

private theorem originMixedLift_inverse : originMixedLift W f hu hv (inputInfinityInverse W) = 1 := by
  have h := congrArg (originMixedLift W f hu hv)
    (IsLocalization.Away.mul_invSelf (S := InputInfinityRing W) (inputInfinityDenominator W))
  simpa only [RingHom.map_mul, RingHom.map_one, originMixedLift_pair,
    inputInfinityDenominator_map_eq_one W f hu hv, one_mul] using! h

/-- Literal equality of output maps on the original affine coordinate ring. -/
theorem inputInfinity_origin_output_ringHom :
    (originMixedLift W f hu hv).comp (inputInfinitySumRingHom W) =
      f.comp (inputInfinityPairRight W) := by
  have hc := inputInfinityCoordinates_map_zero W f hu hv
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change originMixedLift W f hu hv
        (inputInfinitySumRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
          f (inputInfinityPairRight W (algebraMap A (AffineCoordinateRing W) a))
      rw [inputInfinitySumRingHom_base]
      change originMixedLift W f hu hv
        (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
          (algebraMap A (InputInfinityPairRing W) a)) = _
      rw [originMixedLift_pair, inputInfinityPairRight_base]
    · change originMixedLift W f hu hv (inputInfinitySumRingHom W (affineX W)) =
        f (inputInfinityPairRight W (affineX W))
      rw [inputInfinitySumRingHom_X, inputInfinitySumX,
        RingHom.map_mul, originMixedLift_pair, originMixedLift_inverse, mul_one]
      exact congrFun hc 0
  · change originMixedLift W f hu hv (inputInfinitySumRingHom W (affineY W)) =
      f (inputInfinityPairRight W (affineY W))
    rw [inputInfinitySumRingHom_Y, inputInfinitySumY,
      RingHom.map_mul, originMixedLift_pair, originMixedLift_inverse, mul_one]
    exact congrFun hc 1

include hu hv in
/-- Agreement for the actual complete mixed-input morphism, including its
old and new addition subcharts. The hypotheses only specify the first input. -/
theorem inputInfinityPairSum_origin_left [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom f) ≫ inputInfinityPairSum W =
      Spec.map (CommRingCat.ofHom (f.comp (inputInfinityPairRight W))) ≫ affineChartInclusion W := by
  have hf : (originMixedLift W f hu hv).comp
      (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)) = f :=
    RingHom.ext (originMixedLift_pair W f hu hv)
  have hs : Spec.map (CommRingCat.ofHom (originMixedLift W f hu hv)) ≫
      inputInfinityNewInclusion W = Spec.map (CommRingCat.ofHom f) := by
    rw [inputInfinityNewInclusion, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((originMixedLift W f hu hv).comp
      (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)))) = _
    rw [hf]
  rw [← hs, Category.assoc, inputInfinityPairSum_new]
  simp only [inputInfinitySum, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((originMixedLift W f hu hv).comp
    (inputInfinitySumRingHom W))) ≫ affineChartInclusion W = _
  rw [inputInfinity_origin_output_ringHom]

theorem inputInfinityPairSum_scheme_origin_left [W.IsElliptic] {T : Scheme.{u}}
    (l : T ⟶ Spec (CommRingCat.of (InputInfinityPairRing W)))
    (b : T ⟶ Spec (CommRingCat.of A))
    (hw : l ≫ inputInfinityPairOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) = b ≫ yOriginSection W) :
    l ≫ inputInfinityPairSum W = l ≫ inputInfinityPairOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) := by
  apply T.affineOpenCover.openCover.hom_ext
  intro k
  let f := Spec.preimage (T.affineOpenCover.f k ≫ l)
  let g := Spec.preimage (T.affineOpenCover.f k ≫ b)
  have hf : Spec.map f = T.affineOpenCover.f k ≫ l := Spec.map_preimage _
  have hg : Spec.map g = T.affineOpenCover.f k ≫ b := Spec.map_preimage _
  have hm : f.hom.comp (inputInfinityPairLeft W) = g.hom.comp (yOriginRingHom W) := by
    have h := congrArg (fun t => T.affineOpenCover.f k ≫ t) hw
    rw [inputInfinityPairOpenInclusion_fst, yOriginSection] at h
    have he : Spec.map f ≫ Spec.map (CommRingCat.ofHom (inputInfinityPairLeft W)) =
        Spec.map g ≫ Spec.map (CommRingCat.ofHom (yOriginRingHom W)) := by
      apply (cancel_mono (inputYChartInclusion W)).mp
      simpa only [hf, hg, Category.assoc] using! h
    simp only [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hu : f.hom (inputInfinityPairLeft W (affineU W)) = 0 := by
    simpa only [RingHom.comp_apply, yOriginRingHom_U, map_zero] using! RingHom.congr_fun hm (affineU W)
  have hv : f.hom (inputInfinityPairLeft W (affineV W)) = 0 := by
    simpa only [RingHom.comp_apply, yOriginRingHom_V, map_zero] using! RingHom.congr_fun hm (affineV W)
  have hs := inputInfinityPairSum_origin_left W f.hom hu hv
  have ht : Spec.map f ≫ inputInfinityPairOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (f.hom.comp (inputInfinityPairRight W))) ≫ affineChartInclusion W := by
    rw [inputInfinityPairOpenInclusion_snd, ← Category.assoc, ← Spec.map_comp]
    rfl
  rw [← ht] at hs
  change Spec.map f ≫ inputInfinityPairSum W = Spec.map f ≫ inputInfinityPairOpenInclusion W ≫
    pullback.snd (structureMorphism W) (structureMorphism W) at hs
  simpa only [hf, Category.assoc] using! hs

end VasiuICM.WeierstrassCubic

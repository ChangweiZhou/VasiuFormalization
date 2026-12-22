import RequestProject.Vasiu.WeierstrassCubicOriginLineAlgebra
import RequestProject.Vasiu.WeierstrassCubicBothInfinityCommutativity

/-! # The actual both-infinite sum with first input the origin -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem bothInfinity_origin_output_ringHom {R : Type u} [CommRing R]
    (f : BothInfinityRing W →+* R)
    (hu : f (bothInfinityInputLeft W (affineU W)) = 0)
    (hv : f (bothInfinityInputLeft W (affineV W)) = 0) :
    f.comp (bothInfinitySumRingHom W) = f.comp (bothInfinityInputRight W) := by
  let fD := f.comp (algebraMap (BothInfinityDRing W) (BothInfinityRing W))
  have hu' : fD (bothInfinityDInput W 0) = 0 := hu
  have hv' : fD (bothInfinityDInput W 1) = 0 := hv
  have hline := bothInfinityLineData_map W fD
  rw [hu', hv'] at hline
  have hj : BothInfinityAlgebra.leadingDenominator (W.map (fD.comp (bothInfinityDBase W)))
      (fD (bothInfinityLineSlope W)) * fD (bothInfinityDInv W) = 1 := by
    simpa [BothInfinityAlgebra.leadingDenominator, BothInfinityAlgebra.differenceNumerator,
      WeierstrassCurve.map, bothInfinityLineSlope] using
      congrArg fD (bothInfinityD_D_inverse W)
  have hc := BothInfinityOverlapAlgebra.LineData.origin_coordinates_cross
    _ _ _ _ _ _ _ _ hline hj
  have hy := congrFun (bothInfinityCoordinates_map_form W fD) 1
  change fD (bothInfinityCoordinates W 1) =
    -1-(fD.comp (bothInfinityDBase W)) W.a₁*fD (bothInfinityCoordinates W 0)-
      (fD.comp (bothInfinityDBase W)) W.a₃*fD (bothInfinityCoordinates W 2) at hy
  have hx : fD (bothInfinityCoordinates W 0) =
      fD (bothInfinityCoordinates W 1)*fD (bothInfinityDInput W 2) := by
    have h := hc 0 1
    change fD (bothInfinityCoordinates W 0)*1 = _ * fD (bothInfinityDInput W 2) at h
    simpa only [mul_one, WeierstrassCurve.map, ← hy] using! h
  have hz : fD (bothInfinityCoordinates W 2) =
      fD (bothInfinityCoordinates W 1)*fD (bothInfinityDInput W 3) := by
    have h := hc 2 1
    change fD (bothInfinityCoordinates W 2)*1 = _ * fD (bothInfinityDInput W 3) at h
    simpa only [mul_one, WeierstrassCurve.map, ← hy] using! h
  let invY := IsLocalization.Away.invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1)
  have hY : fD (bothInfinityCoordinates W 1)*f invY = 1 := by
    simpa only [map_mul, map_one] using! congrArg f
      (IsLocalization.Away.mul_invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change f (bothInfinitySumRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
        f (bothInfinityInputRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
      rw [bothInfinitySumRingHom_base]
      change fD (bothInfinityDBase W a) =
        fD (bothInfinityDInputRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
      rw [bothInfinityDInputRight_base]
    · change f (bothInfinitySumRingHom W (affineU W)) =
        f (bothInfinityInputRight W (affineU W))
      rw [bothInfinitySumRingHom_U, bothInfinityOutput, map_mul]
      change fD (bothInfinityCoordinates W 0)*f invY = fD (bothInfinityDInput W 2)
      rw [hx]
      calc
        _ = (fD (bothInfinityCoordinates W 1)*f invY)*fD (bothInfinityDInput W 2) := by ring
        _ = _ := by rw [hY, one_mul]
  · change f (bothInfinitySumRingHom W (affineV W)) =
      f (bothInfinityInputRight W (affineV W))
    rw [bothInfinitySumRingHom_V, bothInfinityOutput, map_mul]
    change fD (bothInfinityCoordinates W 2)*f invY = fD (bothInfinityDInput W 3)
    rw [hz]
    calc
      _ = (fD (bothInfinityCoordinates W 1)*f invY)*fD (bothInfinityDInput W 3) := by ring
      _ = _ := by rw [hY, one_mul]

/-- The first input condition determines the actual sum on every source scheme. -/
theorem bothInfinitySum_origin_left {T : Scheme.{u}}
    (l : T ⟶ bothInfinityScheme W) (b : T ⟶ Spec (CommRingCat.of A))
    (hw : l ≫ bothInfinityOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) = b ≫ yOriginSection W) :
    l ≫ bothInfinitySum W = l ≫ bothInfinityOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) := by
  apply T.affineOpenCover.openCover.hom_ext
  intro k
  let f := Spec.preimage (T.affineOpenCover.f k ≫ l)
  let g := Spec.preimage (T.affineOpenCover.f k ≫ b)
  have hf : Spec.map f = T.affineOpenCover.f k ≫ l := Spec.map_preimage _
  have hg : Spec.map g = T.affineOpenCover.f k ≫ b := Spec.map_preimage _
  have hm : f.hom.comp (bothInfinityInputLeft W) = g.hom.comp (yOriginRingHom W) := by
    have h := congrArg (fun t => T.affineOpenCover.f k ≫ t) hw
    rw [bothInfinityOpenInclusion_fst, yOriginSection] at h
    have he : Spec.map f ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputLeft W)) =
        Spec.map g ≫ Spec.map (CommRingCat.ofHom (yOriginRingHom W)) := by
      apply (cancel_mono (inputYChartInclusion W)).mp
      simpa only [hf, hg, Category.assoc] using! h
    simp only [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hu : f.hom (bothInfinityInputLeft W (affineU W)) = 0 := by
    simpa only [RingHom.comp_apply, yOriginRingHom_U, map_zero] using! RingHom.congr_fun hm (affineU W)
  have hv : f.hom (bothInfinityInputLeft W (affineV W)) = 0 := by
    simpa only [RingHom.comp_apply, yOriginRingHom_V, map_zero] using! RingHom.congr_fun hm (affineV W)
  have hs : Spec.map f ≫ bothInfinitySum W = Spec.map f ≫ bothInfinityOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) := by
    rw [bothInfinityOpenInclusion_snd]
    simp only [bothInfinitySum, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (f.hom.comp (bothInfinitySumRingHom W))) ≫ _ =
      Spec.map (CommRingCat.ofHom (f.hom.comp (bothInfinityInputRight W))) ≫ _
    rw [bothInfinity_origin_output_ringHom W f.hom hu hv]
  simpa only [hf, Category.assoc] using! hs

end VasiuICM.WeierstrassCubic

import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapGeometry
import RequestProject.Vasiu.WeierstrassCubicBothInfinityReversedOverlapAlgebra
import RequestProject.Vasiu.WeierstrassCubicBothInfinityLineUniqueness
import RequestProject.Vasiu.WeierstrassCubicAffinePairSwap

/-! # Symmetry on genuine intersections of the both-infinite addition chart

The chart is not assumed invariant under input exchange. On a common source,
monicity of the original Y-chart recovers the exchanged input coordinate maps.
The actual two denominator inverses determine a unique line and third point.
No input-coordinate difference is cancelled.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


theorem bothInfinitySumRingHom_compare_swap {R : Type u} [CommRing R]
    (f g : BothInfinityRing W →+* R)
    (hl : f.comp (bothInfinityInputLeft W) = g.comp (bothInfinityInputRight W))
    (hr : f.comp (bothInfinityInputRight W) = g.comp (bothInfinityInputLeft W)) :
    f.comp (bothInfinitySumRingHom W) = g.comp (bothInfinitySumRingHom W) := by
  let fD := f.comp (algebraMap (BothInfinityDRing W) (BothInfinityRing W))
  let gD := g.comp (algebraMap (BothInfinityDRing W) (BothInfinityRing W))
  have hb : fD.comp (bothInfinityDBase W) = gD.comp (bothInfinityDBase W) := by
    apply RingHom.ext
    intro a
    have h := RingHom.congr_fun hl ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
    change f (bothInfinityToRing W (bothInfinityPairLeft W
      ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))) =
      g (bothInfinityToRing W (bothInfinityPairRight W
        ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))) at h
    simp only [bothInfinityPairLeft_base, bothInfinityPairRight_base] at h
    exact h
  have hu : fD (bothInfinityDInput W 0) = gD (bothInfinityDInput W 2) :=
    RingHom.congr_fun hl (affineU W)
  have hv : fD (bothInfinityDInput W 1) = gD (bothInfinityDInput W 3) :=
    RingHom.congr_fun hl (affineV W)
  have hs : fD (bothInfinityDInput W 2) = gD (bothInfinityDInput W 0) :=
    RingHom.congr_fun hr (affineU W)
  have ht : fD (bothInfinityDInput W 3) = gD (bothInfinityDInput W 1) :=
    RingHom.congr_fun hr (affineV W)
  have hline := bothInfinityLineData_map W fD
  have hline' := BothInfinityOverlapAlgebra.LineData.swap _ _ _ _ _ _ _ _ _
    (bothInfinityLineData_map W gD)
  rw [← hb, ← hu, ← hv, ← hs, ← ht] at hline'
  have hi : BothInfinityAlgebra.differenceDenominator (W.map (fD.comp (bothInfinityDBase W)))
      (fD (bothInfinityDInput W 0)) (fD (bothInfinityDInput W 1))
      (fD (bothInfinityDInput W 3)) * fD (bothInfinityDAInv W) = 1 := by
    simpa [BothInfinityAlgebra.differenceDenominator, WeierstrassCurve.map] using!
      congrArg fD (bothInfinityD_A_inverse W)
  have hj : BothInfinityAlgebra.leadingDenominator (W.map (fD.comp (bothInfinityDBase W)))
      (fD (bothInfinityLineSlope W)) * fD (bothInfinityDInv W) = 1 := by
    simpa [BothInfinityAlgebra.leadingDenominator, BothInfinityAlgebra.differenceNumerator,
      WeierstrassCurve.map, bothInfinityLineSlope] using
      congrArg fD (bothInfinityD_D_inverse W)
  have huniq := BothInfinityOverlapAlgebra.LineData.unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hline hline' hi hj
  have hx : fD (bothInfinityCoordinates W 0) = gD (bothInfinityCoordinates W 0) := huniq.2.2.1
  have hz : fD (bothInfinityCoordinates W 2) = gD (bothInfinityCoordinates W 2) := huniq.2.2.2
  have hy : fD (bothInfinityCoordinates W 1) = gD (bothInfinityCoordinates W 1) := by
    have hf := congrFun (bothInfinityCoordinates_map_form W fD) 1
    have hg := congrFun (bothInfinityCoordinates_map_form W gD) 1
    rw [hf, hg]
    change -1 - (fD.comp (bothInfinityDBase W)) W.a₁ * fD (bothInfinityCoordinates W 0) -
        (fD.comp (bothInfinityDBase W)) W.a₃ * fD (bothInfinityCoordinates W 2) =
      -1 - (gD.comp (bothInfinityDBase W)) W.a₁ * gD (bothInfinityCoordinates W 0) -
        (gD.comp (bothInfinityDBase W)) W.a₃ * gD (bothInfinityCoordinates W 2)
    rw [hb, hx, hz]
  let invY := IsLocalization.Away.invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1)
  have hfY : fD (bothInfinityCoordinates W 1) * f invY = 1 := by
    simpa only [map_mul, map_one] using! congrArg f
      (IsLocalization.Away.mul_invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))
  have hgY : gD (bothInfinityCoordinates W 1) * g invY = 1 := by
    simpa only [map_mul, map_one] using! congrArg g
      (IsLocalization.Away.mul_invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))
  have hinv : f invY = g invY := by
    calc
      f invY = f invY * (gD (bothInfinityCoordinates W 1) * g invY) := by rw [hgY, mul_one]
      _ = (fD (bothInfinityCoordinates W 1) * f invY) * g invY := by rw [hy]; ring
      _ = g invY := by rw [hfY, one_mul]
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change f (bothInfinitySumRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
        g (bothInfinitySumRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
      rw [bothInfinitySumRingHom_base]
      exact RingHom.congr_fun hb a
    · change f (bothInfinitySumRingHom W (affineU W)) = g (bothInfinitySumRingHom W (affineU W))
      rw [bothInfinitySumRingHom_U, bothInfinityOutput, map_mul, map_mul]
      change fD (bothInfinityCoordinates W 0) * f invY = gD (bothInfinityCoordinates W 0) * g invY
      rw [hx, hinv]
  · change f (bothInfinitySumRingHom W (affineV W)) = g (bothInfinitySumRingHom W (affineV W))
    rw [bothInfinitySumRingHom_V, bothInfinityOutput, map_mul, map_mul]
    change fD (bothInfinityCoordinates W 2) * f invY = gD (bothInfinityCoordinates W 2) * g invY
    rw [hz, hinv]

/-- Equality of the actual addition outputs whenever their actual inputs swap. -/
theorem bothInfinity_scheme_compare_swap {T : Scheme.{u}}
    (l r : T ⟶ bothInfinityScheme W)
    (hw : l ≫ bothInfinityOpenInclusion W ≫ projectivePairSwap W =
      r ≫ bothInfinityOpenInclusion W) :
    l ≫ bothInfinitySum W = r ≫ bothInfinitySum W := by
  apply T.affineOpenCover.openCover.hom_ext
  intro k
  let f := Spec.preimage (T.affineOpenCover.f k ≫ l)
  let g := Spec.preimage (T.affineOpenCover.f k ≫ r)
  have hf : Spec.map f = T.affineOpenCover.f k ≫ l := Spec.map_preimage _
  have hg : Spec.map g = T.affineOpenCover.f k ≫ r := Spec.map_preimage _
  have hmaps : Spec.map f ≫ bothInfinityOpenInclusion W ≫ projectivePairSwap W =
      Spec.map g ≫ bothInfinityOpenInclusion W := by
    rw [hf, hg]
    simpa only [Category.assoc] using! congrArg (fun t => T.affineOpenCover.f k ≫ t) hw
  have hleft : f.hom.comp (bothInfinityInputLeft W) = g.hom.comp (bothInfinityInputRight W) := by
    have h := congrArg (fun t => t ≫ pullback.snd (structureMorphism W) (structureMorphism W)) hmaps
    simp only [Category.assoc, projectivePairSwap, pullbackSymmetry_hom_comp_snd,
      bothInfinityOpenInclusion_fst, bothInfinityOpenInclusion_snd] at h
    have he : Spec.map f ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputLeft W)) =
        Spec.map g ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputRight W)) := by
      apply (cancel_mono (inputYChartInclusion W)).mp
      simpa only [Category.assoc] using! h
    simp only [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hright : f.hom.comp (bothInfinityInputRight W) = g.hom.comp (bothInfinityInputLeft W) := by
    have h := congrArg (fun t => t ≫ pullback.fst (structureMorphism W) (structureMorphism W)) hmaps
    simp only [Category.assoc, projectivePairSwap, pullbackSymmetry_hom_comp_fst,
      bothInfinityOpenInclusion_snd, bothInfinityOpenInclusion_fst] at h
    have he : Spec.map f ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputRight W)) =
        Spec.map g ≫ Spec.map (CommRingCat.ofHom (bothInfinityInputLeft W)) := by
      apply (cancel_mono (inputYChartInclusion W)).mp
      simpa only [Category.assoc] using! h
    simp only [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hsum : Spec.map f ≫ bothInfinitySum W = Spec.map g ≫ bothInfinitySum W := by
    simp only [bothInfinitySum, ← Category.assoc, ← Spec.map_comp]
    have he := bothInfinitySumRingHom_compare_swap W f.hom g.hom hleft hright
    change Spec.map (CommRingCat.ofHom (f.hom.comp (bothInfinitySumRingHom W))) ≫ _ =
      Spec.map (CommRingCat.ofHom (g.hom.comp (bothInfinitySumRingHom W))) ≫ _
    rw [he]
  rw [hf, hg] at hsum
  simpa only [Category.assoc] using! hsum

end VasiuICM.WeierstrassCubic

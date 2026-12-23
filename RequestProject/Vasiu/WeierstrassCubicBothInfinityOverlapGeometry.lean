import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapChart
import RequestProject.Vasiu.WeierstrassCubicNormalizedComparison
import RequestProject.Vasiu.WeierstrassCubicFirstProjectiveAddition

/-! # The actual second-affine intersections of the both-infinity chart

The further localization at the second input's Z/Y coordinate is proved to
be the categorical intersection with the mixed input chart and with the
whole first-projective addition domain. This file only concerns inputs;
the equality of the two output addition formulas is a separate theorem.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


def bothInfinityInputLeft : YAffineRing W →+* BothInfinityRing W :=
  (bothInfinityToRing W).comp (bothInfinityPairLeft W)

def bothInfinityInputRight : YAffineRing W →+* BothInfinityRing W :=
  (bothInfinityToRing W).comp (bothInfinityPairRight W)

@[reassoc] theorem bothInfinityOpenInclusion_fst :
    bothInfinityOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (bothInfinityInputLeft W)) ≫ inputYChartInclusion W := by
  rw [← bothInfinityOpenToPair_inclusion, Category.assoc, bothInfinityPairOpenInclusion_fst,
    bothInfinityOpenToPair_eq, ← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem bothInfinityOpenInclusion_snd :
    bothInfinityOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (bothInfinityInputRight W)) ≫ inputYChartInclusion W := by
  rw [← bothInfinityOpenToPair_inclusion, Category.assoc, bothInfinityPairOpenInclusion_snd,
    bothInfinityOpenToPair_eq, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem bothInfinitySecondAffineInclusion_opensRange :
    (bothInfinitySecondAffineInclusion W).opensRange = PrimeSpectrum.basicOpen (bothInfinitySecondZ W) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (BothInfinitySecondAffineRing W) (bothInfinitySecondZ W)

theorem bothInfinitySecondAffine_second_projective :
    Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineRight W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineSecond W)) ≫ affineChartInclusion W := by
  change Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineRight W)) ≫
      (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  refine normalizedYZ_compare W
    ![bothInfinitySecondAffineInput W 2, 1, bothInfinitySecondAffineInput W 3]
    ![bothInfinitySecondAffineInput W 2, 1, bothInfinitySecondAffineInput W 3]
    1 (bothInfinitySecondAffineInvT W) ?_ ?_ ?_
    (bothInfinitySecondAffineRight W) (bothInfinitySecondAffineSecond W) ?_ ?_ ?_ ?_ ?_
  · exact one_mul 1
  · exact bothInfinitySecondAffineInvT_spec W
  · intro i j
    exact mul_comm _ _
  · intro a
    rw [bothInfinitySecondAffineRight_base, bothInfinitySecondAffineSecond_base]
  · change bothInfinitySecondAffineInput W 2 = bothInfinitySecondAffineInput W 2 * 1
    rw [mul_one]
  · change bothInfinitySecondAffineInput W 3 = bothInfinitySecondAffineInput W 3 * 1
    rw [mul_one]
  · exact bothInfinitySecondAffineSecond_X W
  · change bothInfinitySecondAffineSecond W (affineY W) = 1 * bothInfinitySecondAffineInvT W
    rw [bothInfinitySecondAffineSecond_Y, one_mul]

/-- The actual D(t) maps have the same two projective inputs. -/
theorem bothInfinitySecondAffine_square :
    bothInfinitySecondAffineInclusion W ≫ bothInfinityOpenInclusion W =
      bothInfinitySecondAffineToMixedScheme W ≫ inputInfinityPairOpenInclusion W := by
  have hl : (bothInfinitySecondAffineToMixed W).comp (inputInfinityPairLeft W) =
      bothInfinitySecondAffineLeft W := RingHom.ext (bothInfinitySecondAffineToMixed_left W)
  have hr : (bothInfinitySecondAffineToMixed W).comp (inputInfinityPairRight W) =
      bothInfinitySecondAffineSecond W := RingHom.ext (bothInfinitySecondAffineToMixed_right W)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, bothInfinityOpenInclusion_fst, inputInfinityPairOpenInclusion_fst]
    simp only [bothInfinitySecondAffineInclusion, bothInfinitySecondAffineToMixedScheme,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineLeft W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom ((bothInfinitySecondAffineToMixed W).comp (inputInfinityPairLeft W))) ≫
        inputYChartInclusion W
    rw [hl]
  · rw [Category.assoc, Category.assoc, bothInfinityOpenInclusion_snd, inputInfinityPairOpenInclusion_snd]
    simp only [bothInfinitySecondAffineInclusion, bothInfinitySecondAffineToMixedScheme,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineRight W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom ((bothInfinitySecondAffineToMixed W).comp (inputInfinityPairRight W))) ≫
        affineChartInclusion W
    rw [hr]
    exact bothInfinitySecondAffine_second_projective W

theorem bothInfinity_preimage_mixed :
    bothInfinityOpenInclusion W ⁻¹ᵁ (inputInfinityPairOpenInclusion W).opensRange =
      (bothInfinitySecondAffineInclusion W).opensRange := by
  rw [inputInfinityPairOpenInclusion_opensRange, Scheme.Hom.preimage_inf,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    bothInfinityOpenInclusion_fst, bothInfinityOpenInclusion_snd]
  simp only [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange,
    Scheme.Hom.preimage_top, top_inf_eq]
  rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    SpecMap_preimage_basicOpen, bothInfinitySecondAffineInclusion_opensRange]
  rfl

/-- No intersection property is assumed: it follows from the exact preimage
and the constructed square of input morphisms. -/
theorem bothInfinitySecondAffine_isPullback_mixed :
    IsPullback (bothInfinitySecondAffineInclusion W) (bothInfinitySecondAffineToMixedScheme W)
      (bothInfinityOpenInclusion W) (inputInfinityPairOpenInclusion W) :=
  (IsOpenImmersion.isPullback (bothInfinitySecondAffineToMixedScheme W) (bothInfinitySecondAffineInclusion W)
    (inputInfinityPairOpenInclusion W) (bothInfinityOpenInclusion W)
    (bothInfinitySecondAffine_square W) (bothInfinity_preimage_mixed W)).flip

def bothInfinitySecondAffineToFirstProjective : bothInfinitySecondAffineScheme W ⟶
    firstProjectiveAdditionScheme W :=
  bothInfinitySecondAffineToMixedScheme W ≫ inputInfinityToFirstProjective W

@[reassoc] theorem bothInfinitySecondAffine_firstProjective_square :
    bothInfinitySecondAffineInclusion W ≫ bothInfinityOpenInclusion W =
      bothInfinitySecondAffineToFirstProjective W ≫ firstProjectiveAdditionInclusion W := by
  simp only [bothInfinitySecondAffineToFirstProjective, Category.assoc,
    inputInfinityToFirstProjective_inclusion]
  exact bothInfinitySecondAffine_square W

theorem bothInfinity_preimage_firstProjective :
    bothInfinityOpenInclusion W ⁻¹ᵁ (firstProjectiveAdditionInclusion W).opensRange =
      (bothInfinitySecondAffineInclusion W).opensRange := by
  change bothInfinityOpenInclusion W ⁻¹ᵁ (firstProjectiveAdditionOpen W).ι.opensRange = _
  rw [Scheme.Opens.opensRange_ι, firstProjectiveAdditionOpen_eq_secondAffine,
    ← Scheme.Hom.comp_preimage, bothInfinityOpenInclusion_snd, Scheme.Hom.comp_preimage,
    affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    SpecMap_preimage_basicOpen, bothInfinitySecondAffineInclusion_opensRange]
  rfl

/-- The same actual localization is the overlap with the whole domain having
an affine second input, not just with one mixed coordinate chart. -/
theorem bothInfinitySecondAffine_isPullback_firstProjective :
    IsPullback (bothInfinitySecondAffineInclusion W) (bothInfinitySecondAffineToFirstProjective W)
      (bothInfinityOpenInclusion W) (firstProjectiveAdditionInclusion W) :=
  (IsOpenImmersion.isPullback (bothInfinitySecondAffineToFirstProjective W) (bothInfinitySecondAffineInclusion W)
    (firstProjectiveAdditionInclusion W) (bothInfinityOpenInclusion W)
    (bothInfinitySecondAffine_firstProjective_square W) (bothInfinity_preimage_firstProjective W)).flip

end VasiuICM.WeierstrassCubic

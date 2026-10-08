import RequestProject.Vasiu.WeierstrassCubicBothInfinityFirstOverlapChart
import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapGeometry
import RequestProject.Vasiu.WeierstrassCubicSecondProjectiveAddition

/-! # The actual first-affine intersections of the both-infinity chart

The first-affine ring uses reversed mixed inputs. Its morphism to the mixed
chart is therefore over the actual projective-pair symmetry. Transporting
back along the restricted symmetry gives the genuine intersection with the
whole second-projective addition domain.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem bothInfinityFirstAffineInclusion_opensRange :
    (bothInfinityFirstAffineInclusion W).opensRange = PrimeSpectrum.basicOpen (bothInfinityFirstZ W) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (BothInfinityFirstAffineRing W) (bothInfinityFirstZ W)

theorem bothInfinityFirstAffine_originalFirst_projective :
    Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineRight W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineSecond W)) ≫ affineChartInclusion W := by
  change Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineRight W)) ≫
      (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  refine normalizedYZ_compare W
    ![bothInfinityFirstAffineInput W 2, 1, bothInfinityFirstAffineInput W 3]
    ![bothInfinityFirstAffineInput W 2, 1, bothInfinityFirstAffineInput W 3]
    1 (bothInfinityFirstAffineInvT W) ?_ ?_ ?_
    (bothInfinityFirstAffineRight W) (bothInfinityFirstAffineSecond W) ?_ ?_ ?_ ?_ ?_
  · exact one_mul 1
  · exact bothInfinityFirstAffineInvT_spec W
  · intro i j
    exact mul_comm _ _
  · intro a
    rw [bothInfinityFirstAffineRight_base, bothInfinityFirstAffineSecond_base]
  · change bothInfinityFirstAffineInput W 2 = bothInfinityFirstAffineInput W 2 * 1
    rw [mul_one]
  · change bothInfinityFirstAffineInput W 3 = bothInfinityFirstAffineInput W 3 * 1
    rw [mul_one]
  · exact bothInfinityFirstAffineSecond_X W
  · change bothInfinityFirstAffineSecond W (affineY W) = 1 * bothInfinityFirstAffineInvT W
    rw [bothInfinityFirstAffineSecond_Y, one_mul]

@[reassoc] theorem bothInfinitySwappedInclusion_fst :
    (bothInfinityOpenInclusion W ≫ projectivePairSwap W) ≫
      pullback.fst (structureMorphism W) (structureMorphism W) =
        Spec.map (CommRingCat.ofHom (bothInfinityInputRight W)) ≫ inputYChartInclusion W := by
  rw [Category.assoc]
  simp only [projectivePairSwap, pullbackSymmetry_hom_comp_fst]
  exact bothInfinityOpenInclusion_snd W

@[reassoc] theorem bothInfinitySwappedInclusion_snd :
    (bothInfinityOpenInclusion W ≫ projectivePairSwap W) ≫
      pullback.snd (structureMorphism W) (structureMorphism W) =
        Spec.map (CommRingCat.ofHom (bothInfinityInputLeft W)) ≫ inputYChartInclusion W := by
  rw [Category.assoc]
  simp only [projectivePairSwap, pullbackSymmetry_hom_comp_snd]
  exact bothInfinityOpenInclusion_fst W

/-- The reversed mixed input map is over the genuine swap of projective inputs. -/
theorem bothInfinityFirstAffine_swapped_square :
    bothInfinityFirstAffineInclusion W ≫ (bothInfinityOpenInclusion W ≫ projectivePairSwap W) =
      bothInfinityFirstAffineToMixedScheme W ≫ inputInfinityPairOpenInclusion W := by
  have hl : (bothInfinityFirstAffineToMixed W).comp (inputInfinityPairLeft W) =
      bothInfinityFirstAffineLeft W := RingHom.ext (bothInfinityFirstAffineToMixed_left W)
  have hr : (bothInfinityFirstAffineToMixed W).comp (inputInfinityPairRight W) =
      bothInfinityFirstAffineSecond W := RingHom.ext (bothInfinityFirstAffineToMixed_right W)
  apply pullback.hom_ext
  · simp only [Category.assoc, projectivePairSwap, pullbackSymmetry_hom_comp_fst,
      bothInfinityOpenInclusion_snd, inputInfinityPairOpenInclusion_fst]
    simp only [bothInfinityFirstAffineInclusion, bothInfinityFirstAffineToMixedScheme,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineLeft W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom ((bothInfinityFirstAffineToMixed W).comp (inputInfinityPairLeft W))) ≫
        inputYChartInclusion W
    rw [hl]
  · simp only [Category.assoc, projectivePairSwap, pullbackSymmetry_hom_comp_snd,
      bothInfinityOpenInclusion_fst, inputInfinityPairOpenInclusion_snd]
    simp only [bothInfinityFirstAffineInclusion, bothInfinityFirstAffineToMixedScheme,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineRight W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom ((bothInfinityFirstAffineToMixed W).comp (inputInfinityPairRight W))) ≫
        affineChartInclusion W
    rw [hr]
    exact bothInfinityFirstAffine_originalFirst_projective W

theorem bothInfinitySwapped_preimage_mixed :
    (bothInfinityOpenInclusion W ≫ projectivePairSwap W) ⁻¹ᵁ (inputInfinityPairOpenInclusion W).opensRange =
      (bothInfinityFirstAffineInclusion W).opensRange := by
  rw [inputInfinityPairOpenInclusion_opensRange, Scheme.Hom.preimage_inf,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    bothInfinitySwappedInclusion_fst, bothInfinitySwappedInclusion_snd]
  simp only [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange,
    Scheme.Hom.preimage_top, top_inf_eq]
  rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    SpecMap_preimage_basicOpen, bothInfinityFirstAffineInclusion_opensRange]
  rfl

theorem bothInfinityFirstAffine_isPullback_mixed_swapped :
    IsPullback (bothInfinityFirstAffineInclusion W) (bothInfinityFirstAffineToMixedScheme W)
      (bothInfinityOpenInclusion W ≫ projectivePairSwap W) (inputInfinityPairOpenInclusion W) :=
  (IsOpenImmersion.isPullback (bothInfinityFirstAffineToMixedScheme W) (bothInfinityFirstAffineInclusion W)
    (inputInfinityPairOpenInclusion W) (bothInfinityOpenInclusion W ≫ projectivePairSwap W)
    (bothInfinityFirstAffine_swapped_square W) (bothInfinitySwapped_preimage_mixed W)).flip

def bothInfinityFirstAffineToSecondProjective : bothInfinityFirstAffineScheme W ⟶
    secondProjectiveAdditionScheme W :=
  bothInfinityFirstAffineToMixedScheme W ≫ inputInfinityToFirstProjective W ≫
    ((projectivePairSwap W).preimageIso (firstProjectiveAdditionOpen W)).inv

@[reassoc] theorem bothInfinityFirstAffineToSecondProjective_toFirst :
    bothInfinityFirstAffineToSecondProjective W ≫ secondProjectiveToFirst W =
      bothInfinityFirstAffineToMixedScheme W ≫ inputInfinityToFirstProjective W := by
  simp only [bothInfinityFirstAffineToSecondProjective, secondProjectiveToFirst,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem bothInfinityFirstAffine_secondProjective_square :
    bothInfinityFirstAffineInclusion W ≫ bothInfinityOpenInclusion W =
      bothInfinityFirstAffineToSecondProjective W ≫ secondProjectiveAdditionInclusion W := by
  apply (cancel_mono (projectivePairSwap W)).mp
  have hi : ((projectivePairSwap W).preimageIso (firstProjectiveAdditionOpen W)).inv ≫
      secondProjectiveAdditionInclusion W ≫ projectivePairSwap W = firstProjectiveAdditionInclusion W :=
    Scheme.Hom.preimageIso_inv_ι _ _
  simp only [bothInfinityFirstAffineToSecondProjective, Category.assoc, hi,
    inputInfinityToFirstProjective_inclusion]
  exact bothInfinityFirstAffine_swapped_square W

theorem bothInfinity_preimage_secondProjective :
    bothInfinityOpenInclusion W ⁻¹ᵁ (secondProjectiveAdditionInclusion W).opensRange =
      (bothInfinityFirstAffineInclusion W).opensRange := by
  change bothInfinityOpenInclusion W ⁻¹ᵁ (secondProjectiveAdditionOpen W).ι.opensRange = _
  rw [Scheme.Opens.opensRange_ι, secondProjectiveAdditionOpen_eq_firstAffine,
    ← Scheme.Hom.comp_preimage, bothInfinityOpenInclusion_fst, Scheme.Hom.comp_preimage,
    affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    SpecMap_preimage_basicOpen, bothInfinityFirstAffineInclusion_opensRange]
  rfl

/-- The same actual localization is the intersection with the entire domain
whose first input is affine, with the original input order restored. -/
theorem bothInfinityFirstAffine_isPullback_secondProjective :
    IsPullback (bothInfinityFirstAffineInclusion W) (bothInfinityFirstAffineToSecondProjective W)
      (bothInfinityOpenInclusion W) (secondProjectiveAdditionInclusion W) :=
  (IsOpenImmersion.isPullback (bothInfinityFirstAffineToSecondProjective W) (bothInfinityFirstAffineInclusion W)
    (secondProjectiveAdditionInclusion W) (bothInfinityOpenInclusion W)
    (bothInfinityFirstAffine_secondProjective_square W) (bothInfinity_preimage_secondProjective W)).flip

end VasiuICM.WeierstrassCubic

import RequestProject.Vasiu.WeierstrassCubicInputInfinityAddition
import RequestProject.Vasiu.WeierstrassCubicInputCover
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # The genuine overlap of the complete Y×Z and Z×Z input pieces

The preimage of the standard projective Z open on the actual Y-coordinate
chart is D(v). This exact open equality and the constructed normalization
square give a categorical pullback by the universal property of open
immersions. No overlap property is supplied as a hypothesis.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private theorem inputY_isLocalizationElem :
    yChartToAffine W
      (HomogeneousLocalization.Away.isLocalizationElem (y_mem_degree W) (z_mem_degree W)) =
        affineV W := by
  rw [HomogeneousLocalization.Away.isLocalizationElem, yChartToAffine_mk, pow_one]
  simp [z, dehomYCubic_quotientMap, yDehomogenize, affineV]

/-- The actual Y-chart preimage of D(Z) is exactly D(Z/Y). -/
theorem inputYChartInclusion_preimage_z :
    inputYChartInclusion W ⁻¹ᵁ Proj.basicOpen (degree W) (z W) =
      PrimeSpectrum.basicOpen (affineV W) := by
  have hi : inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (yChartToAffine W)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
    simp only [inputYChartInclusion, yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
    rfl
  rw [hi, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := degree W)
      (y_mem_degree W) (by decide : 0 < (1 : ℕ)) (z_mem_degree W) (by decide : 0 < (1 : ℕ)),
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (inputY_isLocalizationElem W)

private def attachmentAffinePairMap :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance attachmentAffinePairMap_isOpenImmersion :
    IsOpenImmersion (attachmentAffinePairMap W) := by
  dsimp only [attachmentAffinePairMap]
  infer_instance

private def attachmentMixedPairMap :
    pullback (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (inputYChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance attachmentMixedPairMap_isOpenImmersion :
    IsOpenImmersion (attachmentMixedPairMap W) := by
  dsimp only [attachmentMixedPairMap]
  infer_instance

theorem affinePairOpenInclusion_opensRange :
    (affinePairOpenInclusion W).opensRange =
      pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange ⊓
      pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange := by
  change ((pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    attachmentAffinePairMap W).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply SetLike.coe_injective
  exact Scheme.Pullback.range_map
    (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
    (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
    (structureMorphism W) (structureMorphism W)
    (affineChartInclusion W) (affineChartInclusion W) (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

theorem inputInfinityPairOpenInclusion_opensRange :
    (inputInfinityPairOpenInclusion W).opensRange =
      pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (inputYChartInclusion W).opensRange ⊓
      pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange := by
  change ((pullbackSpecIso A (YAffineRing W) (AffineCoordinateRing W)).inv ≫
    attachmentMixedPairMap W).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply SetLike.coe_injective
  exact Scheme.Pullback.range_map
    (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
    (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
    (structureMorphism W) (structureMorphism W)
    (inputYChartInclusion W) (affineChartInclusion W) (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

@[reassoc] theorem affinePairOpenInclusion_fst :
    affinePairOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫ affineChartInclusion W := by
  change (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    attachmentAffinePairMap W ≫ pullback.fst (structureMorphism W) (structureMorphism W) = _
  simp only [attachmentAffinePairMap, pullback.map, Category.assoc,
    pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rfl

@[reassoc] theorem affinePairOpenInclusion_snd :
    affinePairOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (tangentPairRight W)) ≫ affineChartInclusion W := by
  change (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    attachmentAffinePairMap W ≫ pullback.snd (structureMorphism W) (structureMorphism W) = _
  simp only [attachmentAffinePairMap, pullback.map, Category.assoc,
    pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

@[reassoc] theorem inputInfinityPairOpenInclusion_fst :
    inputInfinityPairOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (inputInfinityPairLeft W)) ≫ inputYChartInclusion W := by
  change (pullbackSpecIso A (YAffineRing W) (AffineCoordinateRing W)).inv ≫
    attachmentMixedPairMap W ≫ pullback.fst (structureMorphism W) (structureMorphism W) = _
  simp only [attachmentMixedPairMap, pullback.map, Category.assoc,
    pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rfl

@[reassoc] theorem inputInfinityPairOpenInclusion_snd :
    inputInfinityPairOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (inputInfinityPairRight W)) ≫ affineChartInclusion W := by
  change (pullbackSpecIso A (YAffineRing W) (AffineCoordinateRing W)).inv ≫
    attachmentMixedPairMap W ≫ pullback.snd (structureMorphism W) (structureMorphism W) = _
  simp only [attachmentMixedPairMap, pullback.map, Category.assoc,
    pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

@[reassoc] theorem inputInfinityPairOpenInclusion_toBase :
    inputInfinityPairOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W =
        Spec.map (CommRingCat.ofHom (algebraMap A (InputInfinityPairRing W))) := by
  rw [← Category.assoc, inputInfinityPairOpenInclusion_fst, Category.assoc,
    inputYChartInclusion_over, ← Spec.map_comp]
  rfl

theorem inputInfinityAffineInclusion_opensRange :
    (inputInfinityAffineInclusion W).opensRange =
      PrimeSpectrum.basicOpen (inputInfinityPairLeft W (affineV W)) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (InputInfinityAffineRing W)
    (inputInfinityPairLeft W (affineV W))

/-- The preimage of the old affine pair under Y×Z is exactly the actual D(v). -/
theorem inputInfinityPair_preimage_affinePair :
    inputInfinityPairOpenInclusion W ⁻¹ᵁ (affinePairOpenInclusion W).opensRange =
      (inputInfinityAffineInclusion W).opensRange := by
  rw [affinePairOpenInclusion_opensRange, Scheme.Hom.preimage_inf,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    inputInfinityPairOpenInclusion_fst, inputInfinityPairOpenInclusion_snd]
  simp only [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange,
    Scheme.Hom.preimage_top, inf_top_eq]
  rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    SpecMap_preimage_basicOpen, inputInfinityAffineInclusion_opensRange]
  rfl

private def inputInfinityAffineHomogeneous : CoordinateRing W →+* InputInfinityAffineRing W :=
  (inputInfinityAffineLeft W).comp (dehomYCubic W)

private theorem inputInfinityAffineHomogeneous_coord (i : Fin 3) :
    inputInfinityAffineHomogeneous W (coord W i) = ![inputInfinityAffineU W, 1, inputInfinityAffineV W] i := by
  fin_cases i <;>
    simp [inputInfinityAffineHomogeneous, coord, dehomYCubic_quotientMap,
      yDehomogenize, inputInfinityAffineU, inputInfinityAffineV, affineU, affineV]

private theorem inputInfinityAffineHomogeneous_base (a : A) :
    inputInfinityAffineHomogeneous W (quotientMap W (MvPolynomial.C a)) = inputInfinityAffineBase W a := by
  change inputInfinityAffineLeft W (dehomYCubic W (quotientMap W (MvPolynomial.C a))) = _
  rw [dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  change inputInfinityAffineLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = _
  exact inputInfinityAffineLeft_base W a

theorem inputInfinityAffine_first_projective :
    Spec.map (CommRingCat.ofHom (inputInfinityAffineLeft W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (inputInfinityAffineFirst W)) ≫ affineChartInclusion W := by
  change Spec.map (CommRingCat.ofHom (inputInfinityAffineLeft W)) ≫
      (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  refine inputYz_compare W (inputInfinityAffineHomogeneous W) 1
    (inputInfinityAffineInv W) ?_ ?_
    (inputInfinityAffineLeft W) (inputInfinityAffineFirst W) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [y, inputInfinityAffineHomogeneous_coord,
      WeierstrassCurve.Projective.fin3_def_ext, one_mul]
  · change inputInfinityAffineHomogeneous W (coord W 2) * inputInfinityAffineInv W = 1
    rw [inputInfinityAffineHomogeneous_coord]
    exact inputInfinityAffineInv_spec W
  · intro a
    rw [inputInfinityAffineLeft_base, inputInfinityAffineHomogeneous_base]
  · rw [inputInfinityAffineHomogeneous_coord]
    change inputInfinityAffineU W = inputInfinityAffineU W * 1
    rw [mul_one]
  · rw [inputInfinityAffineHomogeneous_coord]
    change inputInfinityAffineV W = inputInfinityAffineV W * 1
    rw [mul_one]
  · intro a
    rw [inputInfinityAffineFirst_base, inputInfinityAffineHomogeneous_base]
  · rw [inputInfinityAffineFirst_X, inputInfinityAffineHomogeneous_coord]
    rfl
  · rw [inputInfinityAffineFirst_Y, inputInfinityAffineHomogeneous_coord]
    change inputInfinityAffineInv W = 1 * inputInfinityAffineInv W
    rw [one_mul]

def inputInfinityAffineToPair : inputInfinityAffineScheme W ⟶
    Spec (CommRingCat.of (SecantPairRing W)) :=
  Spec.map (CommRingCat.ofHom (inputInfinityAffinePair W))

theorem inputInfinityAffine_square :
    inputInfinityAffineInclusion W ≫ inputInfinityPairOpenInclusion W =
      inputInfinityAffineToPair W ≫ affinePairOpenInclusion W := by
  have hl : (inputInfinityAffinePair W).comp (tangentPairLeft W) = inputInfinityAffineFirst W :=
    RingHom.ext (inputInfinityAffinePair_left W)
  have hr : (inputInfinityAffinePair W).comp (tangentPairRight W) = inputInfinityAffineRight W :=
    RingHom.ext (inputInfinityAffinePair_right W)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, inputInfinityPairOpenInclusion_fst, affinePairOpenInclusion_fst]
    simp only [inputInfinityAffineInclusion, inputInfinityAffineToPair,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (inputInfinityAffineLeft W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom ((inputInfinityAffinePair W).comp (tangentPairLeft W))) ≫
        affineChartInclusion W
    rw [hl]
    exact inputInfinityAffine_first_projective W
  · rw [Category.assoc, Category.assoc, inputInfinityPairOpenInclusion_snd, affinePairOpenInclusion_snd]
    simp only [inputInfinityAffineInclusion, inputInfinityAffineToPair,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (inputInfinityAffineRight W)) ≫ affineChartInclusion W =
      Spec.map (CommRingCat.ofHom ((inputInfinityAffinePair W).comp (tangentPairRight W))) ≫
        affineChartInclusion W
    rw [hr]

/-- The genuine categorical intersection of the two complete input pieces. -/
theorem inputInfinityAffine_isPullback :
    IsPullback (inputInfinityAffineInclusion W) (inputInfinityAffineToPair W)
      (inputInfinityPairOpenInclusion W) (affinePairOpenInclusion W) :=
  (IsOpenImmersion.isPullback (inputInfinityAffineToPair W) (inputInfinityAffineInclusion W)
    (affinePairOpenInclusion W) (inputInfinityPairOpenInclusion W)
    (inputInfinityAffine_square W) (inputInfinityPair_preimage_affinePair W)).flip

theorem inputInfinityAffine_attachment_sum [W.IsElliptic] :
    inputInfinityAffineInclusion W ≫ inputInfinityPairSum W =
      inputInfinityAffineToPair W ≫ affinePairSum W := by
  rw [inputInfinityPairSum_affine]
  rfl

end VasiuICM.WeierstrassCubic

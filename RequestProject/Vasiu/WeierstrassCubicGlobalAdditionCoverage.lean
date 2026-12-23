import RequestProject.Vasiu.WeierstrassCubicAtLeastOneAffineAddition
import RequestProject.Vasiu.WeierstrassCubicBothInfinityCoverage
import RequestProject.Vasiu.WeierstrassCubicInputSquareCover

/-! # The two final addition domains cover the original projective square

Use the checked four actual input charts. Three already lie in the open where
at least one input is affine. On Y×Y, use the checked three-open cover by the
two ordinary-input loci and the actual both-infinity localization. This is a
domain theorem only; no pending equality of output formulas is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private def coverageYYPairMap :
    pullback (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
        (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (inputYChartInclusion W) (inputYChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)

private instance coverageYYPairMap_isOpenImmersion : IsOpenImmersion (coverageYYPairMap W) := by
  dsimp only [coverageYYPairMap]
  infer_instance

theorem bothInfinityPairOpenInclusion_opensRange :
    (bothInfinityPairOpenInclusion W).opensRange =
      pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (inputYChartInclusion W).opensRange ⊓
      pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (inputYChartInclusion W).opensRange := by
  change ((pullbackSpecIso A (YAffineRing W) (YAffineRing W)).inv ≫ coverageYYPairMap W).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply SetLike.coe_injective
  exact Scheme.Pullback.range_map
    (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
    (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
    (structureMorphism W) (structureMorphism W)
    (inputYChartInclusion W) (inputYChartInclusion W) (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)

theorem bothInfinityPair_firstAffine_preimage :
    bothInfinityPairOpenInclusion W ⁻¹ᵁ
      (pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ (affineChartInclusion W).opensRange) =
      PrimeSpectrum.basicOpen (bothInfinityInput W 1) := by
  rw [← Scheme.Hom.comp_preimage, bothInfinityPairOpenInclusion_fst,
    Scheme.Hom.comp_preimage, affineChartInclusion_opensRange,
    inputYChartInclusion_preimage_z, SpecMap_preimage_basicOpen]
  rfl

theorem bothInfinityPair_secondAffine_preimage :
    bothInfinityPairOpenInclusion W ⁻¹ᵁ
      (pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ (affineChartInclusion W).opensRange) =
      PrimeSpectrum.basicOpen (bothInfinityInput W 3) := by
  rw [← Scheme.Hom.comp_preimage, bothInfinityPairOpenInclusion_snd,
    Scheme.Hom.comp_preimage, affineChartInclusion_opensRange,
    inputYChartInclusion_preimage_z, SpecMap_preimage_basicOpen]
  rfl

/-- Transport the checked Y×Y three-open cover into the original square. -/
theorem bothInfinityPairOpenInclusion_le_finalDomains :
    (bothInfinityPairOpenInclusion W).opensRange ≤
      atLeastOneAffineAdditionOpen W ⊔ (bothInfinityOpenInclusion W).opensRange := by
  intro p hp
  obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
  have hq : q ∈ PrimeSpectrum.basicOpen (bothInfinityInput W 1) ⊔
      (PrimeSpectrum.basicOpen (bothInfinityInput W 3) ⊔ (bothInfinityOpenToPair W).opensRange) := by
    rw [bothInfinityPairCover_sup_eq_top]
    trivial
  rcases hq with hv | ht | hnew
  · apply Or.inl
    rw [atLeastOneAffineAdditionOpen_eq]
    apply Or.inl
    have h : q ∈ bothInfinityPairOpenInclusion W ⁻¹ᵁ
        (pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
          (affineChartInclusion W).opensRange) := by
      rw [bothInfinityPair_firstAffine_preimage]
      exact hv
    exact h
  · apply Or.inl
    rw [atLeastOneAffineAdditionOpen_eq]
    apply Or.inr
    have h : q ∈ bothInfinityPairOpenInclusion W ⁻¹ᵁ
        (pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
          (affineChartInclusion W).opensRange) := by
      rw [bothInfinityPair_secondAffine_preimage]
      exact ht
    exact h
  · apply Or.inr
    obtain ⟨r, hr⟩ := Scheme.Hom.mem_opensRange.mp hnew
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨r, ?_⟩
    have h := congrArg (fun f => f r) (bothInfinityOpenToPair_inclusion W)
    simpa only [Scheme.Hom.comp_apply, hr] using! h.symm

private theorem inputProjectiveChart_mem_of_range (b : Bool) (p : projectiveScheme W)
    (hp : p ∈ Set.range ((inputProjectiveOpenCover W).f b)) : p ∈ inputChartOpen W b := by
  change p ∈ Set.range (inputChartOpen W b).ι at hp
  obtain ⟨q, rfl⟩ := hp
  exact q.property

private theorem inputSquare_firstAffine_le (b : Bool) :
    (inputSquareChartInclusion W false b).opensRange ≤ atLeastOneAffineAdditionOpen W := by
  intro p hp
  have h : p ∈ Set.range (inputSquareChartInclusion W false b) := hp
  rw [inputSquareChartInclusion_range] at h
  rw [atLeastOneAffineAdditionOpen_eq]
  apply Or.inl
  change pullback.fst (structureMorphism W) (structureMorphism W) p ∈ (affineChartInclusion W).opensRange
  rw [affineChartInclusion_opensRange]
  exact inputProjectiveChart_mem_of_range W false _ h.1

private theorem inputSquare_secondAffine_le (a : Bool) :
    (inputSquareChartInclusion W a false).opensRange ≤ atLeastOneAffineAdditionOpen W := by
  intro p hp
  have h : p ∈ Set.range (inputSquareChartInclusion W a false) := hp
  rw [inputSquareChartInclusion_range] at h
  rw [atLeastOneAffineAdditionOpen_eq]
  apply Or.inr
  change pullback.snd (structureMorphism W) (structureMorphism W) p ∈ (affineChartInclusion W).opensRange
  rw [affineChartInclusion_opensRange]
  exact inputProjectiveChart_mem_of_range W false _ h.2

private theorem inputSquare_bothY_le :
    (inputSquareChartInclusion W true true).opensRange ≤ (bothInfinityPairOpenInclusion W).opensRange := by
  intro p hp
  have h : p ∈ Set.range (inputSquareChartInclusion W true true) := hp
  rw [inputSquareChartInclusion_range] at h
  rw [bothInfinityPairOpenInclusion_opensRange]
  constructor
  · change pullback.fst (structureMorphism W) (structureMorphism W) p ∈ (inputYChartInclusion W).opensRange
    rw [inputYChartInclusion_opensRange]
    exact inputProjectiveChart_mem_of_range W true _ h.1
  · change pullback.snd (structureMorphism W) (structureMorphism W) p ∈ (inputYChartInclusion W).opensRange
    rw [inputYChartInclusion_opensRange]
    exact inputProjectiveChart_mem_of_range W true _ h.2

/-- The two genuine final domains cover the complete original relative square.
This domain theorem needs no ellipticity or output-agreement hypothesis. -/
theorem globalAdditionDomains_sup_eq_top :
    atLeastOneAffineAdditionOpen W ⊔ (bothInfinityOpenInclusion W).opensRange = ⊤ := by
  apply top_unique
  rw [← inputSquareOpenCover_iSup_range W]
  refine iSup_le fun i => ?_
  rcases i with ⟨a, b⟩
  cases a <;> cases b
  · exact (inputSquare_firstAffine_le W false).trans le_sup_left
  · exact (inputSquare_firstAffine_le W true).trans le_sup_left
  · exact (inputSquare_secondAffine_le W true).trans le_sup_left
  · exact (inputSquare_bothY_le W).trans (bothInfinityPairOpenInclusion_le_finalDomains W)

end VasiuICM.WeierstrassCubic

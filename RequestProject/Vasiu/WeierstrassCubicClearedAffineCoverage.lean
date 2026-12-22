import RequestProject.Vasiu.WeierstrassCubicClearedCoverageAlgebra
import RequestProject.Vasiu.WeierstrassCubicClearedUnionAddition

/-! # The four-chart union is the entire affine-pair open

Under `[W.IsElliptic]`, the existing four-chart addition domain is exactly the
image of the actual affine-pair square in the projective cubic's relative
square. The proof uses the four-member affine cover constructed from the unit
ideal theorem. No input-infinity coverage or group law is asserted.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def clearedCoveragePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance clearedCoveragePairInclusion_isOpenImmersion :
    IsOpenImmersion (clearedCoveragePairInclusion W) := by
  dsimp only [clearedCoveragePairInclusion]
  infer_instance

/-- The actual affine-pair spectrum as an open in the projective cubic's
relative square. Its body is the common inclusion used by all four charts. -/
def affinePairOpenInclusion : Spec (CommRingCat.of (SecantPairRing W)) ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    clearedCoveragePairInclusion W

instance affinePairOpenInclusion_isOpenImmersion :
    IsOpenImmersion (affinePairOpenInclusion W) := by
  dsimp only [affinePairOpenInclusion]
  infer_instance

variable [W.IsElliptic]

theorem clearedAdditionAffinePairCover_zero :
    (clearedAdditionAffinePairCover W).f (0 : Fin 4) ≫ affinePairOpenInclusion W =
      secantOpenInclusion W := rfl

theorem clearedAdditionAffinePairCover_one :
    (clearedAdditionAffinePairCover W).f (1 : Fin 4) ≫ affinePairOpenInclusion W =
      tangentNeighborhoodOpenInclusion W := rfl

theorem clearedAdditionAffinePairCover_two :
    (clearedAdditionAffinePairCover W).f (2 : Fin 4) ≫ affinePairOpenInclusion W =
      clearedSecantYOpenInclusion W := rfl

theorem clearedAdditionAffinePairCover_three :
    (clearedAdditionAffinePairCover W).f (3 : Fin 4) ≫ affinePairOpenInclusion W =
      clearedTangentYOpenInclusion W := rfl

/-- Composing the affine open cover with the actual affine-pair inclusion
covers exactly that affine-pair image. -/
theorem clearedAdditionAffinePairCover_iSup_range :
    (⨆ i : Fin 4,
      ((clearedAdditionAffinePairCover W).f i ≫ affinePairOpenInclusion W).opensRange) =
      (affinePairOpenInclusion W).opensRange := by
  simp_rw [Scheme.Hom.opensRange_comp]
  rw [← Scheme.Hom.image_iSup]
  have hc : (⨆ i : Fin 4, ((clearedAdditionAffinePairCover W).f i).opensRange) = ⊤ :=
    (clearedAdditionAffinePairCover W).openCover.iSup_opensRange
  rw [hc, Scheme.Hom.image_top_eq_opensRange]

private theorem fourSup_eq_iSup {L : Type*} [CompleteLattice L] (f : Fin 4 → L) :
    (f 2 ⊔ f 0) ⊔ (f 3 ⊔ f 1) = ⨆ i, f i := by
  apply le_antisymm
  · exact sup_le (sup_le (le_iSup f 2) (le_iSup f 0))
      (sup_le (le_iSup f 3) (le_iSup f 1))
  · refine iSup_le fun i => ?_
    fin_cases i
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_of_le_right le_sup_right
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_right le_sup_left

/-- Ellipticity upgrades the four-chart union to the entire affine-pair open. -/
theorem clearedAdditionOpen_eq_affinePair :
    clearedAdditionOpen W = (affinePairOpenInclusion W).opensRange := by
  let f : Fin 4 → (pullback (structureMorphism W) (structureMorphism W)).Opens :=
    fun i => ((clearedAdditionAffinePairCover W).f i ≫ affinePairOpenInclusion W).opensRange
  have h0 : f 0 = (secantOpenInclusion W).opensRange := by
    dsimp only [f]
    apply SetLike.coe_injective
    change Set.range _ = Set.range _
    rw [clearedAdditionAffinePairCover_zero]
    rfl
  have h1 : f 1 = (tangentNeighborhoodOpenInclusion W).opensRange := by
    dsimp only [f]
    apply SetLike.coe_injective
    change Set.range _ = Set.range _
    rw [clearedAdditionAffinePairCover_one]
    rfl
  have h2 : f 2 = (clearedSecantYOpenInclusion W).opensRange := by
    dsimp only [f]
    apply SetLike.coe_injective
    change Set.range _ = Set.range _
    rw [clearedAdditionAffinePairCover_two]
    rfl
  have h3 : f 3 = (clearedTangentYOpenInclusion W).opensRange := by
    dsimp only [f]
    apply SetLike.coe_injective
    change Set.range _ = Set.range _
    rw [clearedAdditionAffinePairCover_three]
    rfl
  calc
    clearedAdditionOpen W =
        ((clearedSecantYOpenInclusion W).opensRange ⊔ (secantOpenInclusion W).opensRange) ⊔
        ((clearedTangentYOpenInclusion W).opensRange ⊔ (tangentNeighborhoodOpenInclusion W).opensRange) :=
      clearedAdditionOpen_eq_four W
    _ = (f 2 ⊔ f 0) ⊔ (f 3 ⊔ f 1) :=
      congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) h2.symm h0.symm)
        (congrArg₂ (· ⊔ ·) h3.symm h1.symm)
    _ = ⨆ i, f i := fourSup_eq_iSup f
    _ = (affinePairOpenInclusion W).opensRange := clearedAdditionAffinePairCover_iSup_range W

end VasiuICM.WeierstrassCubic

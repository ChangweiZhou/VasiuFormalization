import RequestProject.Vasiu.SchemeDominance
import RequestProject.Vasiu.WeierstrassCubicYRegularity
import RequestProject.Vasiu.WeierstrassCubicInputInfinityAttachment
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # The actual affine chart is scheme-theoretically dense

On the Z chart the inclusion is an isomorphism. On the Y chart its
preimage is D(V), whose actual localization map is injective over every
commutative coefficient ring. Local factorizations therefore show that
the original affine-chart inclusion has zero scheme-theoretic kernel.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The genuine D(V) overlap inside the actual Y-coordinate spectrum. -/
def affineYOverlapScheme : Scheme :=
  Spec (CommRingCat.of (Localization.Away (affineV W)))

def affineYOverlapInclusion : affineYOverlapScheme W ⟶
    Spec (CommRingCat.of (YAffineRing W)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (YAffineRing W) (Localization.Away (affineV W))))

instance affineYOverlapInclusion_isOpenImmersion :
    IsOpenImmersion (affineYOverlapInclusion W) := by
  dsimp only [affineYOverlapInclusion]
  infer_instance

instance affineYOverlapInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (affineYOverlapInclusion W) :=
  schemeTheoreticallyDominant_Spec_map _ (affineV_localization_injective W)

theorem affineYOverlapInclusion_opensRange :
    (affineYOverlapInclusion W).opensRange = PrimeSpectrum.basicOpen (affineV W) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range
    (Localization.Away (affineV W)) (affineV W)

private theorem affineYOverlap_range_subset :
    Set.range (affineYOverlapInclusion W ≫ inputYChartInclusion W) ⊆
      Set.range (affineChartInclusion W) := by
  rintro p ⟨q, rfl⟩
  change affineYOverlapInclusion W q ∈
    inputYChartInclusion W ⁻¹ᵁ (affineChartInclusion W).opensRange
  rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    ← affineYOverlapInclusion_opensRange W]
  exact Scheme.Hom.mem_opensRange.mpr ⟨q, rfl⟩

/-- Normalization into the genuine affine chart, obtained from its open image. -/
def affineYOverlapToAffine : affineYOverlapScheme W ⟶
    Spec (CommRingCat.of (AffineCoordinateRing W)) :=
  IsOpenImmersion.lift (affineChartInclusion W)
    (affineYOverlapInclusion W ≫ inputYChartInclusion W) (affineYOverlap_range_subset W)

@[reassoc] theorem affineYOverlapToAffine_inclusion :
    affineYOverlapToAffine W ≫ affineChartInclusion W =
      affineYOverlapInclusion W ≫ inputYChartInclusion W :=
  IsOpenImmersion.lift_fac _ _ _

/-- The localization used in the density proof is the actual Y/Z intersection. -/
theorem affineYOverlap_isPullback :
    IsPullback (affineYOverlapInclusion W) (affineYOverlapToAffine W)
      (inputYChartInclusion W) (affineChartInclusion W) :=
  (IsOpenImmersion.isPullback (affineYOverlapToAffine W) (affineYOverlapInclusion W)
    (affineChartInclusion W) (inputYChartInclusion W)
    (affineYOverlapToAffine_inclusion W).symm (by
      rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
        affineYOverlapInclusion_opensRange])).flip

private def densityChart : Bool → Scheme.{u}
  | false => Spec (CommRingCat.of (AffineCoordinateRing W))
  | true => Spec (CommRingCat.of (YAffineRing W))

private def densityChartInclusion : ∀ b, densityChart W b ⟶ projectiveScheme W
  | false => affineChartInclusion W
  | true => inputYChartInclusion W

private def densityOpenCover : (projectiveScheme W).OpenCover where
  I₀ := Bool
  X := densityChart W
  f := densityChartInclusion W
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro p
      have hp : p ∈ (inputYChartInclusion W).opensRange ⊔
          (affineChartInclusion W).opensRange := by
        rw [inputChartInclusions_sup_eq_top]
        trivial
      rcases hp with hy | hz
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hy
        exact ⟨true, q, hq⟩
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hz
        exact ⟨false, q, hq⟩
    · intro b
      cases b <;> dsimp only [densityChartInclusion] <;> infer_instance

/-- The actual Z-chart inclusion is schematically dominant over an arbitrary base. -/
instance affineChartInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (affineChartInclusion W) := by
  apply schemeTheoreticallyDominant_of_openCover_factors
    (affineChartInclusion W) (densityOpenCover W)
  intro b
  cases b
  · exact ⟨_, 𝟙 _, 𝟙 _, inferInstance, rfl⟩
  · exact ⟨_, affineYOverlapInclusion W, affineYOverlapToAffine W,
      inferInstance, (affineYOverlapToAffine_inclusion W).symm⟩

/-- Quasi-compactness needed for flat base change of the dense affine chart. -/
instance affineChartInclusion_quasiCompact : QuasiCompact (affineChartInclusion W) := by
  letI : Scheme.IsSeparated (projectiveScheme W) := by
    change Scheme.IsSeparated (Proj (degree W))
    infer_instance
  infer_instance

/-- The actual affine chart remains schematically dominant after every flat base change. -/
theorem affineChartInclusion_flat_baseChange {T : Scheme.{u}}
    (g : T ⟶ projectiveScheme W) [Flat g] :
    IsSchemeTheoreticallyDominant (pullback.snd (affineChartInclusion W) g) :=
  inferInstance

end VasiuICM.WeierstrassCubic

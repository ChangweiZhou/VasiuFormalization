import RequestProject.Vasiu.NativeCubicAffineCoordinateOpens
import RequestProject.Vasiu.WeierstrassCubicProjectiveNegation

/-! The actual x-invertible affine open is invariant under native negation. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K)

theorem nativePuncturedAffineChart_image :
    (nativePuncturedAffineChart W).opensRange =
      affineChartInclusion W ''ᵁ PrimeSpectrum.basicOpen (affineX W) := by
  rw [nativePuncturedAffineChart_opensRange,
    ← Scheme.Hom.image_preimage_eq_opensRange_inf, nativeAffineChart_preimage_x]

theorem nativePuncturedAffineChart_negation_mapsTo :
    Set.MapsTo (projectiveNegation W)
      (nativePuncturedAffineChart W).opensRange
      (nativePuncturedAffineChart W).opensRange := by
  rw [nativePuncturedAffineChart_image]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨affineNegation W q, ?_, ?_⟩
  · have h : q ∈ affineNegation W ⁻¹ᵁ PrimeSpectrum.basicOpen (affineX W) := by
      unfold affineNegation
      rw [SpecMap_preimage_basicOpen]
      change q ∈ PrimeSpectrum.basicOpen (affineNegationRingHom W (affineX W))
      rw [affineNegationRingHom_X]
      exact hq
    exact h
  · simpa only [Scheme.Hom.comp_apply] using!
      congrArg (fun f : Spec (CommRingCat.of (AffineCoordinateRing W)) ⟶ projectiveScheme W => f q)
        (projectiveNegation_affine W).symm

theorem nativePuncturedAffineChart_negation_preimage :
    projectiveNegation W ⁻¹ᵁ (nativePuncturedAffineChart W).opensRange =
      (nativePuncturedAffineChart W).opensRange := by
  apply TopologicalSpace.Opens.ext
  ext p
  constructor
  · intro hp
    have h := nativePuncturedAffineChart_negation_mapsTo W hp
    have hi : projectiveNegation W (projectiveNegation W p) = p := by
      change (projectiveNegation W ≫ projectiveNegation W) p = p
      rw [projectiveNegation_involutive]
      rfl
    rw [hi] at h
    exact h
  · exact fun hp => nativePuncturedAffineChart_negation_mapsTo W hp

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativePuncturedAffineChart_negation_mapsTo
#print axioms VasiuICM.WeierstrassCubic.nativePuncturedAffineChart_negation_preimage

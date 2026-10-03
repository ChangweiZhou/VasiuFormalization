import RequestProject.Vasiu.WeierstrassCubicTriplingInfinityComponent

/-! # The disjoint affine and infinity components of the actual fibre

These are actual open images in the global scheme pullback. Their cover uses
the established (v,Q) cover of the Y-source quotient, and disjointness uses
the actual zero section lying outside the original Z-chart.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A))

theorem zeroInfinityFibreMap_opensRange :
    (zeroInfinityFibreMap a1 a3 hΔ h3).opensRange =
      zeroYFibreMap a1 a3 hΔ ''ᵁ PrimeSpectrum.basicOpen (zeroYFibreQ a1 a3) := by
  change ((Scheme.Spec.mapIso (triplingInfinityRingEquiv a1 a3 h3).toCommRingCatIso.op).hom ≫
    infinityLocalizationι a1 a3 ≫ zeroYFibreMap a1 a3 hΔ).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp]
  congr 1
  exact TopologicalSpace.Opens.ext (infinityLocalizationι_range a1 a3)

include h3 in
theorem zeroYFibre_point_mem_v_or_Q (p : PrimeSpectrum (TriplingZeroYRing a1 a3)) :
    p ∈ PrimeSpectrum.basicOpen (zeroYFibreV a1 a3) ∨
      p ∈ PrimeSpectrum.basicOpen (zeroYFibreQ a1 a3) := by
  by_contra h
  push_neg at h
  change ¬ (zeroYFibreV a1 a3 ∉ p.asIdeal) ∧ ¬ (zeroYFibreQ a1 a3 ∉ p.asIdeal) at h
  have hle : Ideal.span {zeroYFibreV a1 a3, zeroYFibreQ a1 a3} ≤ p.asIdeal := by
    rw [Ideal.span_le]
    rintro b (rfl | hb)
    · exact not_not.mp h.1
    · rcases Set.mem_singleton_iff.mp hb with rfl
      exact not_not.mp h.2
  rw [zeroYFibreV_Q_span_eq_top a1 a3 h3] at hle
  exact p.isPrime.ne_top (top_le_iff.mp hle)

/-- Membership in the affine component is precisely the original source Z condition. -/
theorem mem_zeroAffineFibreMap_iff (p : TriplingZeroFibre a1 a3 hΔ) :
    p ∈ (zeroAffineFibreMap a1 a3 hΔ).opensRange ↔
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) p ∈
        Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)) := by
  rw [zeroAffineFibreMap_opensRange]
  change _ ∈ Proj.basicOpen _ (z (curve a1 a3) * zeroImageY a1 a3) ↔ _
  rw [Proj.basicOpen_mul]
  exact and_iff_left (zeroFibre_source_mem_imageY a1 a3 hΔ p)

/-- The two constructed component maps cover the full underlying scheme fibre. -/
theorem zeroFibre_components_cover :
    (zeroInfinityFibreMap a1 a3 hΔ h3).opensRange ⊔
      (zeroAffineFibreMap a1 a3 hΔ).opensRange = ⊤ := by
  apply top_le_iff.mp
  intro p _
  have hp : p ∈ (zeroAffineFibreMap a1 a3 hΔ).opensRange ⊔
      (zeroYFibreMap a1 a3 hΔ).opensRange := by
    rw [zeroFibre_affine_y_cover]
    trivial
  rcases hp with ha | ⟨q, rfl⟩
  · exact Or.inr ha
  rcases zeroYFibre_point_mem_v_or_Q a1 a3 h3 q with hv | hq
  · right
    apply (mem_zeroAffineFibreMap_iff a1 a3 hΔ _).mpr
    change q ∈ zeroYFibreMap a1 a3 hΔ ⁻¹ᵁ
      (pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ⁻¹ᵁ
        Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)))
    rwa [zeroYFibreMap_preimage_zOpen]
  · left
    rw [zeroInfinityFibreMap_opensRange]
    exact ⟨q, hq, rfl⟩

/-- The open components are disjoint, using the actual infinity projection. -/
theorem zeroFibre_components_disjoint :
    Disjoint (zeroInfinityFibreMap a1 a3 hΔ h3).opensRange
      (zeroAffineFibreMap a1 a3 hΔ).opensRange := by
  apply disjoint_iff.mpr
  apply bot_unique
  rintro p ⟨⟨q, rfl⟩, hp⟩
  have hz := (mem_zeroAffineFibreMap_iff a1 a3 hΔ _).mp hp
  rw [← Scheme.Hom.comp_apply, zeroInfinityFibreMap_fst] at hz
  exact False.elim (zeroSection_not_mem_zOpen (curve a1 a3) q hz)

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibre_components_cover
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibre_components_disjoint

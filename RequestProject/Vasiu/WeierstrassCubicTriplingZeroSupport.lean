import RequestProject.Vasiu.WeierstrassCubicTriplingScheme
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The target Z-branch contains no point of the actual zero fibre

The existing zero section has empty inverse image of the target Z-open.
Consequently the target-Z branch of the proved tripling cover contributes
an empty scheme to the pullback. This is used only as an empty-open argument;
no point-counting criterion for a scheme isomorphism is asserted.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual zero section lies outside the target affine Z-chart. -/
theorem zeroSection_preimage_zOpen :
    zeroSection W ⁻¹ᵁ Proj.basicOpen (degree W) (z W) = ⊥ := by
  rw [zeroSection_eq_yAway, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := degree W)
      (y_mem_degree W) (by decide) (z_mem_degree W) (by decide)]
  change PrimeSpectrum.basicOpen (zeroAway W (y W) (zeroCoordinateEvaluation_y W)
    (Away.isLocalizationElem (y_mem_degree W) (z_mem_degree W))) = ⊥
  simp only [Away.isLocalizationElem, zeroAway_awayMk, pow_one]
  have hz : zeroCoordinateEvaluation W (z W) = 0 := by simp [z]
  rw [hz, PrimeSpectrum.basicOpen_zero]

theorem zeroSection_not_mem_zOpen (p : Spec (CommRingCat.of A)) :
    zeroSection W p ∉ Proj.basicOpen (degree W) (z W) := by
  intro h
  have hp : p ∈ zeroSection W ⁻¹ᵁ Proj.basicOpen (degree W) (z W) := h
  rw [zeroSection_preimage_zOpen] at hp
  exact hp

namespace Tripling
variable (a1 a3 : A) (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))

/-- The Z-target branch of the actual tripling cover has empty pullback against zero. -/
theorem triplingZeroZBranch_isEmpty :
    IsEmpty (pullback (triplingChartι a1 a3 1 ≫ projectiveTripling a1 a3 hΔ)
      (zeroSection (curve a1 a3)) : Scheme) := by
  apply Scheme.isEmpty_pullback
  apply Set.disjoint_left.mpr
  rintro p ⟨q, rfl⟩ ⟨r, hr⟩
  have hp : (triplingChartι a1 a3 1 ≫ projectiveTripling a1 a3 hΔ) q ∈
      Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)) := by
    rw [triplingZChartι_projectiveTripling]
    rw [← Proj.opensRange_awayι (degree (curve a1 a3)) (z (curve a1 a3))
      (z_mem_degree (curve a1 a3)) (by decide)]
    exact ⟨Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 (z (curve a1 a3)))) q, rfl⟩
  exact zeroSection_not_mem_zOpen (curve a1 a3) r (by rw [hr]; exact hp)


/-- The actual underlying scheme zero fibre. -/
abbrev TriplingZeroFibre : Scheme :=
  pullback (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))

/-- The pulled-back target-Y branch of the already proved source cover. -/
def zeroFibreYMap :
    pullback (triplingChartι a1 a3 0 ≫ projectiveTripling a1 a3 hΔ)
      (zeroSection (curve a1 a3)) ⟶ TriplingZeroFibre a1 a3 hΔ :=
  (Scheme.Pullback.openCoverOfLeft (triplingCover a1 a3 hΔ)
    (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))).f (0 : Fin 2)

instance zeroFibreYMap_isOpenImmersion : IsOpenImmersion (zeroFibreYMap a1 a3 hΔ) := by
  unfold zeroFibreYMap
  infer_instance

/-- The other branch is empty, so the actual Y-branch covers the entire zero fibre. -/
theorem zeroFibreYMap_surjective : Function.Surjective (zeroFibreYMap a1 a3 hΔ) := by
  let c := Scheme.Pullback.openCoverOfLeft (triplingCover a1 a3 hΔ)
    (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))
  intro p
  obtain ⟨i, q, hq⟩ := c.exists_eq p
  change Fin 2 at i
  fin_cases i
  · exact ⟨q, hq⟩
  · exact False.elim ((triplingZeroZBranch_isEmpty a1 a3 hΔ).false q)

instance zeroFibreYMap_isIso : IsIso (zeroFibreYMap a1 a3 hΔ) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr (zeroFibreYMap_surjective a1 a3 hΔ)

/-- Restriction to the actual target-Y branch loses no scheme structure in the fibre. -/
def zeroFibreYIso :
    pullback (triplingChartι a1 a3 0 ≫ projectiveTripling a1 a3 hΔ)
      (zeroSection (curve a1 a3)) ≅ TriplingZeroFibre a1 a3 hΔ :=
  asIso (zeroFibreYMap a1 a3 hΔ)

@[reassoc] theorem zeroFibreYIso_over :
    (zeroFibreYIso a1 a3 hΔ).hom ≫
        pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
      pullback.snd (triplingChartι a1 a3 0 ≫ projectiveTripling a1 a3 hΔ)
        (zeroSection (curve a1 a3)) := by
  simp only [zeroFibreYIso, asIso_hom, zeroFibreYMap,
    Scheme.Pullback.openCoverOfLeft_f, pullback.map, pullback.lift_snd, Category.comp_id]
  rfl

end Tripling
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.zeroSection_preimage_zOpen
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingZeroZBranch_isEmpty

#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibreYIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibreYIso_over

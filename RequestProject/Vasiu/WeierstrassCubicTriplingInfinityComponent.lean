import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreOpenCover

/-! # The multiplicity-one infinity component in the actual scheme fibre

The proved Q-localization of the actual Y-source quotient gives an open
immersion from Spec A into the global fibre. Its projection to the original
curve is the existing zero section, with no thickening and no group input.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A))

/-- The actual localization inclusion of the infinity open. -/
def infinityLocalizationι : Spec (CommRingCat.of (TriplingInfinityRing a1 a3)) ⟶
    Spec (CommRingCat.of (TriplingZeroYRing a1 a3)) :=
  Spec.map (CommRingCat.ofHom (infinityLocalization a1 a3))

instance infinityLocalizationι_isOpenImmersion : IsOpenImmersion (infinityLocalizationι a1 a3) := by
  unfold infinityLocalizationι infinityLocalization
  infer_instance

theorem infinityLocalizationι_range :
    Set.range (infinityLocalizationι a1 a3) =
      (PrimeSpectrum.basicOpen (zeroYFibreQ a1 a3) : Set (PrimeSpectrum (TriplingZeroYRing a1 a3))) :=
  PrimeSpectrum.localization_away_comap_range _ _

/-- The coefficient ring maps through the actual multiplicity-one infinity localization. -/
def zeroInfinityFibreMap : Spec (CommRingCat.of A) ⟶ TriplingZeroFibre a1 a3 hΔ :=
  (Scheme.Spec.mapIso (triplingInfinityRingEquiv a1 a3 h3).toCommRingCatIso.op).hom ≫
    infinityLocalizationι a1 a3 ≫ zeroYFibreMap a1 a3 hΔ

instance zeroInfinityFibreMap_isOpenImmersion :
    IsOpenImmersion (zeroInfinityFibreMap a1 a3 hΔ h3) := by
  unfold zeroInfinityFibreMap
  infer_instance

@[reassoc] theorem zeroYFibreMap_fst :
    zeroYFibreMap a1 a3 hΔ ≫
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
    Spec.map (CommRingCat.ofHom (zeroYQuotient a1 a3)) ≫ infinityChartι a1 a3 := by
  rw [zeroYFibreMap, Category.assoc, zeroFibrePullbackMap_fst,
    zeroInfinityChartFibreIso_fst_assoc]

/-- The open infinity component projects to the actual, already constructed zero. -/
@[reassoc] theorem zeroInfinityFibreMap_fst :
    zeroInfinityFibreMap a1 a3 hΔ h3 ≫
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
    zeroSection (curve a1 a3) := by
  rw [zeroInfinityFibreMap, Category.assoc, Category.assoc, zeroYFibreMap_fst,
    infinityChartι_eq_affine]
  change Spec.map (CommRingCat.ofHom (infinityAugmentation a1 a3 h3)) ≫
    Spec.map (CommRingCat.ofHom (infinityLocalization a1 a3)) ≫
    Spec.map (CommRingCat.ofHom (zeroYQuotient a1 a3)) ≫
    Spec.map (CommRingCat.ofHom ((zeroYMap a1 a3).comp
      (yChartToAffine (curve a1 a3)))) ≫ sourceYChartι a1 a3 = _
  rw [zeroSection_eq_targetY, zeroTargetYι]
  simp only [← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ sourceYChartι a1 a3)
  apply RingHom.ext
  intro b
  exact infinityAugmentation_source a1 a3 h3 (yChartToAffine (curve a1 a3) b)

/-- The zero-fibre projection agrees with its original source-base composite. -/
@[reassoc] theorem zeroFibre_source_over :
    pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ≫
      structureMorphism (curve a1 a3) =
    pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) := by
  calc
    _ = pullback.fst _ _ ≫ projectiveTripling a1 a3 hΔ ≫ structureMorphism (curve a1 a3) := by
      rw [projectiveTripling_over]
    _ = pullback.snd _ _ ≫ zeroSection (curve a1 a3) ≫ structureMorphism (curve a1 a3) := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    _ = _ := by rw [zeroSection_over, Category.comp_id]

@[reassoc] theorem zeroInfinityFibreMap_over :
    zeroInfinityFibreMap a1 a3 hΔ h3 ≫
      pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) = 𝟙 _ := by
  rw [← zeroFibre_source_over, zeroInfinityFibreMap_fst_assoc, zeroSection_over]

/-- On the Y-source fibre, membership in the original Z-chart is exactly D(v). -/
theorem zeroYFibreMap_preimage_zOpen :
    zeroYFibreMap a1 a3 hΔ ⁻¹ᵁ
      (pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ⁻¹ᵁ
        Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3))) =
      PrimeSpectrum.basicOpen (zeroYFibreV a1 a3) := by
  rw [← Scheme.Hom.comp_preimage, zeroYFibreMap_fst,
    infinityChartι_eq_affine, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    sourceYChartι, Proj.awayι_preimage_basicOpen (𝒜 := degree (curve a1 a3))
      (y_mem_degree (curve a1 a3)) (by decide) (z_mem_degree (curve a1 a3)) (by decide)]
  change PrimeSpectrum.basicOpen
    (zeroYFibreSourceMap a1 a3 (yChartToAffine (curve a1 a3)
      (Away.isLocalizationElem (y_mem_degree (curve a1 a3)) (z_mem_degree (curve a1 a3))))) = _
  simp only [Away.isLocalizationElem, yChartToAffine_mk, pow_one]
  have hz : dehomYCubic (curve a1 a3) (z (curve a1 a3)) = affineV (curve a1 a3) := by
    simp [z, coord, yDehomogenize, affineV]
  rw [hz]
  rfl

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroInfinityFibreMap_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroInfinityFibreMap_fst
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroInfinityFibreMap_over
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroYFibreMap_preimage_zOpen

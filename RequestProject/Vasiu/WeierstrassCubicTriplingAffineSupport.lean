import RequestProject.Vasiu.WeierstrassCubicTriplingPreimageOpen
import RequestProject.Vasiu.WeierstrassCubicTriplingAffineFormula
import RequestProject.Vasiu.WeierstrassCubicChartInverse

/-! # The whole inverse image of the actual affine target chart

For the constructed projective map, the inverse image of the target Z-chart
is D_+(phi(Z)). The actual HZ polynomial is divisible by Z, so that entire
open lies in the source Z-chart. Its existing psi-localized source map is
therefore the whole affine preimage, not a selected subset of the fibre.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

/-- HZ vanishes on Z=0 over every coefficient ring, with no reducedness assumption. -/
theorem imageZ_basicOpen_le_z :
    Proj.basicOpen (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) ≤
      Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)) := by
  intro p hp
  change triplingCoordinateHom a1 a3 (z (curve a1 a3)) ∉ p.asHomogeneousIdeal at hp
  change z (curve a1 a3) ∉ p.asHomogeneousIdeal
  intro hz
  apply hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let f := Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
  have hZ : f (z (curve a1 a3)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  change f (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2)) = 0
  rw [triplingCoordinateHom_coord]
  change f (quotientMap (curve a1 a3) (HZ a1 a3)) = 0
  rw [quotientMap_HZ, map_hz]
  change f (coord (curve a1 a3) 2) = 0 at hZ
  rw [hZ, hz_at_z_zero]

/-- The actual affine target-chart inclusion, over the original coefficient ring. -/
def triplingTargetZι : Spec (CommRingCat.of (AffineCoordinateRing (curve a1 a3))) ⟶
    projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (chartToAffine (curve a1 a3))) ≫ zChartInclusion (curve a1 a3)

instance triplingZChartInclusion_isOpenImmersion :
    IsOpenImmersion (zChartInclusion (curve a1 a3)) := by
  unfold zChartInclusion
  infer_instance

instance triplingTargetZι_isOpenImmersion : IsOpenImmersion (triplingTargetZι a1 a3) := by
  unfold triplingTargetZι
  let e := Scheme.Spec.mapIso (zChartRingEquiv (curve a1 a3)).toCommRingCatIso.op
  change IsOpenImmersion (e.hom ≫ _)
  infer_instance

theorem triplingTargetZι_opensRange :
    (triplingTargetZι a1 a3).opensRange = Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)) := by
  let e := Scheme.Spec.mapIso (zChartRingEquiv (curve a1 a3)).toCommRingCatIso.op
  change (e.hom ≫ zChartInclusion (curve a1 a3)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι _ _ _ _

theorem triplingAffineSourceι_eq_localization :
    triplingAffineSourceι a1 a3 =
      Spec.map (CommRingCat.ofHom
        (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3))) ≫
          triplingTargetZι a1 a3 := by
  rw [triplingAffineSourceι, triplingTargetZι, ← Category.assoc, ← Spec.map_comp]
  rfl

instance triplingAffineSourceι_isOpenImmersion : IsOpenImmersion (triplingAffineSourceι a1 a3) := by
  rw [triplingAffineSourceι_eq_localization]
  infer_instance

private theorem targetChart_preimage_degreeNine
    (g : CoordinateRing (curve a1 a3)) (hg : g ∈ degree (curve a1 a3) 9) :
    triplingTargetZι a1 a3 ⁻¹ᵁ Proj.basicOpen (degree (curve a1 a3)) g =
      PrimeSpectrum.basicOpen (dehomCubic (curve a1 a3) g) := by
  have hι : zChartInclusion (curve a1 a3) =
      Proj.awayι (degree (curve a1 a3)) (z (curve a1 a3))
        (z_mem_degree (curve a1 a3)) (by decide) := rfl
  rw [triplingTargetZι, Scheme.Hom.comp_preimage, hι,
    Proj.awayι_preimage_basicOpen (𝒜 := degree (curve a1 a3))
      (z_mem_degree (curve a1 a3)) (by decide) hg (by decide)]
  change PrimeSpectrum.basicOpen (chartToAffine (curve a1 a3)
    (Away.isLocalizationElem (z_mem_degree (curve a1 a3)) hg)) = _
  simp only [Away.isLocalizationElem, chartToAffine_mk, pow_one]

theorem triplingTargetZι_preimage_imageZ :
    triplingTargetZι a1 a3 ⁻¹ᵁ
      Proj.basicOpen (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) =
        PrimeSpectrum.basicOpen (affineTriplingPsi a1 a3) := by
  calc
    _ = PrimeSpectrum.basicOpen (dehomCubic (curve a1 a3)
        (triplingCoordinateHom a1 a3 (z (curve a1 a3)))) :=
      targetChart_preimage_degreeNine a1 a3 _ (triplingCoordinate_mem_degree a1 a3 1 _
        (z_mem_degree (curve a1 a3)))
    _ = _ := by rw [dehom_triplingCoordinate_z, PrimeSpectrum.basicOpen_pow _ 3 (by decide)]

private theorem opensRange_congr {X Y : Scheme.{u}} (f g : X ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) : f.opensRange = g.opensRange := by
  subst g
  rfl

private theorem opensRange_comp_eq_of_preimage {X Y Z : Scheme.{u}}
    (i : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    (U : Z.Opens) (hi : i.opensRange = j ⁻¹ᵁ U) (hU : U ≤ j.opensRange) :
    (i ≫ j).opensRange = U := by
  rw [Scheme.Hom.opensRange_comp, hi, Scheme.Hom.image_preimage_eq_opensRange_inf,
    inf_eq_right.mpr hU]

/-- The psi-localization is the entire projective inverse image of the affine target. -/
theorem triplingAffineSourceι_opensRange :
    (triplingAffineSourceι a1 a3).opensRange =
      Proj.basicOpen (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) := by
  let l : Spec (CommRingCat.of (TriplingAffineDomain a1 a3)) ⟶
      Spec (CommRingCat.of (AffineCoordinateRing (curve a1 a3))) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)))
  have hl : l.opensRange = PrimeSpectrum.basicOpen (affineTriplingPsi a1 a3) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range
      (TriplingAffineDomain a1 a3) (affineTriplingPsi a1 a3))
  have hi : l.opensRange = triplingTargetZι a1 a3 ⁻¹ᵁ
      Proj.basicOpen (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) :=
    hl.trans (triplingTargetZι_preimage_imageZ a1 a3).symm
  have hU : Proj.basicOpen (degree (curve a1 a3))
      (triplingCoordinateHom a1 a3 (z (curve a1 a3))) ≤ (triplingTargetZι a1 a3).opensRange := by
    rw [triplingTargetZι_opensRange]
    exact imageZ_basicOpen_le_z a1 a3
  have h := opensRange_comp_eq_of_preimage l (triplingTargetZι a1 a3) _ hi hU
  exact (opensRange_congr _ _ (triplingAffineSourceι_eq_localization a1 a3)).trans h

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffineSourceι_opensRange

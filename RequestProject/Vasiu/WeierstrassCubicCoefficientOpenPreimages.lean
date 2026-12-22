import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientMap

/-!
# Coordinate-open preimages under the projective coefficient morphism

The inverse image of each standard coordinate open is the corresponding
coordinate open of the coefficient-changed cubic. The proof computes the
inverse image on each of the actual Y- and Z-charts, using preservation of
coordinate ratios, and then uses their proved cover of the source.

The coefficient rings are arbitrary commutative rings. No open-preimage or
cartesian property is assumed, and no global pullback assertion is made.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private theorem zAwayι_preimage_coord (i : Fin 3) :
    Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ⁻¹ᵁ
        Proj.basicOpen (degree W) (coord W i) =
      PrimeSpectrum.basicOpen (ratio W i) := by
  simpa only [Away.isLocalizationElem, pow_one, ratio] using!
    (Proj.awayι_preimage_basicOpen (𝒜 := degree W)
      (f_deg := z_mem_degree W) (hm := by decide)
      (g_deg := coord_mem_degree W i) (hm' := by decide))

private theorem yAwayι_preimage_coord (i : Fin 3) :
    Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ⁻¹ᵁ
        Proj.basicOpen (degree W) (coord W i) =
      PrimeSpectrum.basicOpen (yRatio W i) := by
  simpa only [Away.isLocalizationElem, pow_one, yRatio] using!
    (Proj.awayι_preimage_basicOpen (𝒜 := degree W)
      (f_deg := y_mem_degree W) (hm := by decide)
      (g_deg := coord_mem_degree W i) (hm' := by decide))

private theorem opens_eq_of_y_z_preimage (U V : (projectiveScheme W).Opens)
    (hy : Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ⁻¹ᵁ U =
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ⁻¹ᵁ V)
    (hz : Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ⁻¹ᵁ U =
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ⁻¹ᵁ V) :
    U = V := by
  ext p
  have hp : p ∈ Proj.basicOpen (degree W) (y W) ⊔
      Proj.basicOpen (degree W) (z W) := by
    rw [y_z_basicOpen_cover]
    trivial
  rcases hp with hp | hp
  · rw [← Proj.opensRange_awayι (degree W) (y W) (y_mem_degree W)
      (by decide)] at hp
    obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    subst p
    exact SetLike.ext_iff.mp hy q
  · rw [← Proj.opensRange_awayι (degree W) (z W) (z_mem_degree W)
      (by decide)] at hp
    obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    subst p
    exact SetLike.ext_iff.mp hz q

variable {B : Type u} [CommRing B] (f : A →+* B)

/-- Every standard coordinate open pulls back to the same coordinate open
on the actual coefficient-changed projective cubic. -/
theorem projectiveCoefficientMap_preimage_coord (i : Fin 3) :
    projectiveCoefficientMap W f ⁻¹ᵁ Proj.basicOpen (degree W) (coord W i) =
      Proj.basicOpen (degree (W.map f)) (coord (W.map f) i) := by
  apply opens_eq_of_y_z_preimage (W.map f)
  · rw [← Scheme.Hom.comp_preimage, yAwayι_projectiveCoefficientMap]
    simpa only [Scheme.Hom.comp_preimage, yAwayι_preimage_coord,
      SpecMap_preimage_basicOpen] using!
      congrArg PrimeSpectrum.basicOpen (yChartCoefficientMap_ratio W f i)
  · rw [← Scheme.Hom.comp_preimage, zAwayι_projectiveCoefficientMap]
    simpa only [Scheme.Hom.comp_preimage, zAwayι_preimage_coord,
      SpecMap_preimage_basicOpen] using!
      congrArg PrimeSpectrum.basicOpen (zChartCoefficientMap_ratio W f i)

/-- The inverse image of the target Y-open is exactly the source Y-open. -/
theorem projectiveCoefficientMap_preimage_y :
    projectiveCoefficientMap W f ⁻¹ᵁ Proj.basicOpen (degree W) (y W) =
      Proj.basicOpen (degree (W.map f)) (y (W.map f)) := by
  simpa only [y] using! projectiveCoefficientMap_preimage_coord W f 1

/-- The inverse image of the target Z-open is exactly the source Z-open. -/
theorem projectiveCoefficientMap_preimage_z :
    projectiveCoefficientMap W f ⁻¹ᵁ Proj.basicOpen (degree W) (z W) =
      Proj.basicOpen (degree (W.map f)) (z (W.map f)) := by
  simpa only [coord, z] using! projectiveCoefficientMap_preimage_coord W f 2

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_preimage_coord
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_preimage_y
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_preimage_z

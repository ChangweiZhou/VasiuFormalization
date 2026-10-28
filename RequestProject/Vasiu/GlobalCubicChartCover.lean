import RequestProject.Vasiu.GlobalHomogeneousCubicScheme

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual quotient-chart range is exactly the preimage of its genuine
projective chart under the global cubic closed immersion. -/
theorem homogeneousCubicChartToScheme_opensRange
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    (homogeneousCubicChartToScheme F hF j).opensRange =
      homogeneousCubicSchemeι F hF ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j) := by
  have hh := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (homogeneousCubicChartToScheme_isPullback F hF j) ⊤
  simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange,
    Scheme.Opens.opensRange_ι] using hh

/-- These actual affine quotient-chart maps cover the genuine global cubic.
This supplies an honest target affine cover for further geometric comparison. -/
theorem homogeneousCubicChartToScheme_cover
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    (⨆ j : Fin 3, (homogeneousCubicChartToScheme F hF j).opensRange) = ⊤ := by
  simp_rw [homogeneousCubicChartToScheme_opensRange]
  rw [← Scheme.Hom.preimage_iSup,threeProjectiveSpace_coordinate_cover]
  exact (homogeneousCubicSchemeι F hF).preimage_top

end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartToScheme_cover

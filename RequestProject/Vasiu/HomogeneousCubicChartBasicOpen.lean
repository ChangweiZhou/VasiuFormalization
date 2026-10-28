import RequestProject.Vasiu.HomogeneousCubicChartCoordinateReadback
import RequestProject.Vasiu.GlobalCubicChartCover

/-! Literal quotient coordinate preimage, needed to transport
the ring-level cubic cover calculations to the actual global target. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousCubicChartToScheme_preimage_coordinate_open
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j i : Fin 3) :
    homogeneousCubicChartToScheme F hF j ⁻¹ᵁ
      (homogeneousCubicSchemeι F hF ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)) =
      PrimeSpectrum.basicOpen (homogeneousCubicChartCoordinate F hF j i) := by
  rw [← Scheme.Hom.comp_preimage,homogeneousCubicChartToScheme_fac]
  unfold homogeneousCubicChartToBasicOpen
  rw [Category.assoc,Proj.basicOpenIsoSpec_inv_ι,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (MvPolynomial.isHomogeneous_X R j)
      (by decide : 0 < (1 : ℕ)) (MvPolynomial.isHomogeneous_X R i)
      (by decide : 0 < (1 : ℕ)),SpecMap_preimage_basicOpen]
  congr 1
  simp only [homogeneousCubicChartCoordinate,Away.isLocalizationElem,pow_one]
  rfl

end VasiuICM

#print axioms VasiuICM.homogeneousCubicChartToScheme_preimage_coordinate_open

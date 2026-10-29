import RequestProject.Vasiu.FilteredCubicNativeGluing
import RequestProject.Vasiu.CubicChartStructuralConstants
import RequestProject.Vasiu.HomogeneousCubicScalarBaseChange

/-! The actual global comparison retains the original coefficient morphism. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic WeierstrassCubicYChart
attribute [local instance] MvPolynomial.gradedAlgebra

@[reassoc] theorem nativeZChart_over {R : Type u} [CommRing R] (W : WeierstrassCurve R) :
    Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (zChartBaseMap W)) :=
  zChartInclusion_over W

@[reassoc] theorem nativeYChart_over {R : Type u} [CommRing R] (W : WeierstrassCurve R) :
    Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (yChartBaseMap W)) := by
  unfold structureMorphism
  rw [← Category.assoc,Proj.awayι_toSpecZero,← Spec.map_comp]
  rfl

variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)
local notation "F" => filteredWeierstrassCubic a1 a2 a3 a4 a6
local notation "hF" => filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
local notation "W" => filteredAffineWeierstrassCurve a1 a2 a3 a4 a6
local notation "C" => filteredCubicTwoChartOpenCover a1 a2 a3 a4 a6

@[reassoc] theorem filteredCubicToNativeProjective_over :
    filteredCubicToNativeProjective a1 a2 a3 a4 a6 ≫ structureMorphism W =
      homogeneousCubicSchemeToSpec F hF := by
  apply (C).hom_ext
  intro i
  change Fin 2 at i
  rw [← Category.assoc,filteredCubicToNativeProjective_chart]
  fin_cases i
  · change (Spec.map (CommRingCat.ofHom
          (filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm.toRingHom) ≫
          Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)) ≫ structureMorphism W =
      homogeneousCubicChartToScheme F hF 0 ≫ homogeneousCubicSchemeToSpec F hF
    rw [Category.assoc,nativeZChart_over,homogeneousCubicSchemeToSpec,
      homogeneousCubicChartToScheme_toSpec,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext r
    exact filteredCubicNativeZChart_inverse_constant a1 a2 a3 a4 a6 r
  · change (Spec.map (CommRingCat.ofHom
          (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toRingHom) ≫
          Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)) ≫ structureMorphism W =
      homogeneousCubicChartToScheme F hF 2 ≫ homogeneousCubicSchemeToSpec F hF
    rw [Category.assoc,nativeYChart_over,homogeneousCubicSchemeToSpec,
      homogeneousCubicChartToScheme_toSpec,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext r
    exact filteredCubicNativeYChart_inverse_constant a1 a2 a3 a4 a6 r

end VasiuICM
#print axioms VasiuICM.filteredCubicToNativeProjective_over

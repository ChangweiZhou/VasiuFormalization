import RequestProject.Vasiu.HomogeneousCubicIdealCompatibility
import RequestProject.Vasiu.OpenIdealSheafBaseChange
import RequestProject.Vasiu.ThreeProjectiveChartQuasiCompact

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual global cubic ideal: finite intersection of the actual chart
kernel pushforwards. Exact chart recovery is PROVED below, not assumed. -/
def homogeneousCubicIdealSheaf {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R)).IdealSheafData :=
  ⨅ j : Fin 3, (homogeneousCubicChartToBasicOpen F hF j).ker.map
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι

/-- Exact recovery of every actual quotient-chart kernel over any base ring. -/
theorem homogeneousCubicIdealSheaf_comap_chart {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    (homogeneousCubicIdealSheaf F hF).comap
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι =
      (homogeneousCubicChartToBasicOpen F hF j).ker := by
  exact idealSheaf_finite_open_glue_restrict
    (fun j : Fin 3 => (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j)).toScheme)
    (fun j => (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j)).ι)
    (fun j => (homogeneousCubicChartToBasicOpen F hF j).ker)
    (homogeneousCubicChartIdealSheaf_compatible F hF) j

abbrev HomogeneousCubicScheme {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :=
  (homogeneousCubicIdealSheaf F hF).subscheme

def homogeneousCubicSchemeι {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    HomogeneousCubicScheme F hF ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  (homogeneousCubicIdealSheaf F hF).subschemeι

instance homogeneousCubicSchemeι_isClosedImmersion {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    IsClosedImmersion (homogeneousCubicSchemeι F hF) := by
  unfold homogeneousCubicSchemeι
  infer_instance

/-- The actual quotient chart maps into the genuine global closed subscheme. -/
def homogeneousCubicChartToScheme {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    Spec (.of (HomogeneousCubicChartRing F hF j)) ⟶ HomogeneousCubicScheme F hF :=
  IsClosedImmersion.lift (homogeneousCubicSchemeι F hF)
    (homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι)
    (by simpa only [homogeneousCubicSchemeι,Scheme.IdealSheafData.ker_subschemeι,
      homogeneousCubicIdealSheaf,Scheme.IdealSheafData.map_ker] using
      (iInf_le (fun k : Fin 3 => (homogeneousCubicChartToBasicOpen F hF k).ker.map
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X k)).ι) j))

@[reassoc] theorem homogeneousCubicChartToScheme_fac {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    homogeneousCubicChartToScheme F hF j ≫ homogeneousCubicSchemeι F hF =
      homogeneousCubicChartToBasicOpen F hF j ≫
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι :=
  IsClosedImmersion.lift_fac _ _ _

/-- Each literal quotient is the actual pullback of the global cubic to its
projective chart; this is scheme-theoretic and retains nilpotents. -/
theorem homogeneousCubicChartToScheme_isPullback {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    IsPullback (homogeneousCubicChartToBasicOpen F hF j)
      (homogeneousCubicChartToScheme F hF j)
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι
      (homogeneousCubicSchemeι F hF) := by
  apply isPullback_of_isClosedImmersion
  · exact (homogeneousCubicChartToScheme_fac F hF j).symm
  · simpa only [homogeneousCubicSchemeι,Scheme.IdealSheafData.ker_subschemeι] using!
      homogeneousCubicIdealSheaf_comap_chart F hF j

instance homogeneousCubicChartToScheme_isOpenImmersion {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    IsOpenImmersion (homogeneousCubicChartToScheme F hF j) :=
  MorphismProperty.of_isPullback (homogeneousCubicChartToScheme_isPullback F hF j) inferInstance

end VasiuICM
#print axioms VasiuICM.homogeneousCubicIdealSheaf_comap_chart
#print axioms VasiuICM.homogeneousCubicChartToScheme_isPullback

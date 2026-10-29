import RequestProject.Vasiu.HomogeneousCubicCoefficientGluing
import RequestProject.Vasiu.FilteredCubicCoefficientInfinity

/-! Literal filtered cubic coefficient morphisms. The equation transport is
an actual polynomial equality, not a claimed definitional equality. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R S : Type u} [CommRing R] [CommRing S]

def homogeneousCubicChartCoefficientMapOfEq (ρ : R →+* S)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3)
    (e : MvPolynomial.map ρ F = G) (j : Fin 3) :
    HomogeneousCubicChartRing F hF j →+* HomogeneousCubicChartRing G hG j := by
  subst G
  exact homogeneousCubicChartCoefficientMap ρ F hF j

def homogeneousCubicCoefficientMapOfEq (ρ : R →+* S)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3)
    (e : MvPolynomial.map ρ F = G) :
    HomogeneousCubicScheme G hG ⟶ HomogeneousCubicScheme F hF := by
  subst G
  exact homogeneousCubicCoefficientMap ρ F hF

@[reassoc] theorem homogeneousCubicCoefficientMapOfEq_chart (ρ : R →+* S)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3)
    (e : MvPolynomial.map ρ F = G) (j : Fin 3) :
    homogeneousCubicChartToScheme G hG j ≫ homogeneousCubicCoefficientMapOfEq ρ F hF G hG e =
      Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMapOfEq ρ F hF G hG e j)) ≫
        homogeneousCubicChartToScheme F hF j := by
  subst G
  exact homogeneousCubicCoefficientMap_chart ρ F hF j

theorem homogeneousCubicChartCoefficientMapOfEq_constant (ρ : R →+* S)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3)
    (e : MvPolynomial.map ρ F = G) (j : Fin 3) (r : R) :
    homogeneousCubicChartCoefficientMapOfEq ρ F hF G hG e j
      (homogeneousCubicChartConstants F hF j r) = homogeneousCubicChartConstants G hG j (ρ r) := by
  subst G
  exact homogeneousCubicChartCoefficientMap_constant ρ F hF j r

theorem homogeneousCubicChartCoefficientMapOfEq_coordinate (ρ : R →+* S)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3)
    (e : MvPolynomial.map ρ F = G) (j i : Fin 3) :
    homogeneousCubicChartCoefficientMapOfEq ρ F hF G hG e j
      (homogeneousCubicChartCoordinate F hF j i) = homogeneousCubicChartCoordinate G hG j i := by
  subst G
  exact homogeneousCubicChartCoefficientMap_coordinate ρ F hF j i

def filteredCubicChartCoefficientMap (ρ : R →+* S) (a1 a2 a3 a4 a6 : R) (j : Fin 3) :=
  homogeneousCubicChartCoefficientMapOfEq ρ _
    (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) _
    (filteredWeierstrassCubic_homogeneous (ρ a1) (ρ a2) (ρ a3) (ρ a4) (ρ a6))
    (filteredWeierstrassCubic_map ρ a1 a2 a3 a4 a6) j

def filteredCubicCoefficientMap (ρ : R →+* S) (a1 a2 a3 a4 a6 : R) :=
  homogeneousCubicCoefficientMapOfEq ρ _
    (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) _
    (filteredWeierstrassCubic_homogeneous (ρ a1) (ρ a2) (ρ a3) (ρ a4) (ρ a6))
    (filteredWeierstrassCubic_map ρ a1 a2 a3 a4 a6)

@[reassoc] theorem filteredCubicCoefficientMap_chart (ρ : R →+* S)
    (a1 a2 a3 a4 a6 : R) (j : Fin 3) :
    homogeneousCubicChartToScheme _
      (filteredWeierstrassCubic_homogeneous (ρ a1) (ρ a2) (ρ a3) (ρ a4) (ρ a6)) j ≫
      filteredCubicCoefficientMap ρ a1 a2 a3 a4 a6 =
    Spec.map (CommRingCat.ofHom (filteredCubicChartCoefficientMap ρ a1 a2 a3 a4 a6 j)) ≫
      homogeneousCubicChartToScheme _ (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) j :=
  homogeneousCubicCoefficientMapOfEq_chart ..
end VasiuICM
#print axioms VasiuICM.homogeneousCubicCoefficientMapOfEq_chart
#print axioms VasiuICM.homogeneousCubicChartCoefficientMapOfEq_constant
#print axioms VasiuICM.homogeneousCubicChartCoefficientMapOfEq_coordinate
#print axioms VasiuICM.filteredCubicCoefficientMap_chart

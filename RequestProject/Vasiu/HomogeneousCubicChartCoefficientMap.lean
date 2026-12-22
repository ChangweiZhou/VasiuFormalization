import RequestProject.Vasiu.HomogeneousCubicChartUniversal
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Actual coefficient-change maps on literal normalized cubic quotient
charts, with generator and evaluation readbacks. -/
noncomputable section
universe u v w
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (ρ : R →+* S) (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)

def homogeneousCubicChartCoefficientMap : HomogeneousCubicChartRing F hF j →+*
    HomogeneousCubicChartRing (MvPolynomial.map ρ F) (hF.map ρ) j :=
  homogeneousCubicChartEvaluation F hF j
    ((homogeneousCubicChartConstants (MvPolynomial.map ρ F) (hF.map ρ) j).comp ρ)
    (homogeneousCubicChartCoordinate (MvPolynomial.map ρ F) (hF.map ρ) j)
    (homogeneousCubicChartCoordinate_self _ _ _) (by
      have h := homogeneousCubicChart_coordinates_equation
        (MvPolynomial.map ρ F) (hF.map ρ) j
      rw [MvPolynomial.eval₂Hom_map_hom] at h
      exact h)

theorem homogeneousCubicChartCoefficientMap_constant (r : R) :
    homogeneousCubicChartCoefficientMap ρ F hF j
      (homogeneousCubicChartConstants F hF j r) =
      homogeneousCubicChartConstants (MvPolynomial.map ρ F) (hF.map ρ) j (ρ r) :=
  homogeneousCubicChartEvaluation_constant ..

theorem homogeneousCubicChartCoefficientMap_coordinate (i : Fin 3) :
    homogeneousCubicChartCoefficientMap ρ F hF j
      (homogeneousCubicChartCoordinate F hF j i) =
      homogeneousCubicChartCoordinate (MvPolynomial.map ρ F) (hF.map ρ) j i :=
  homogeneousCubicChartEvaluation_coordinate ..

theorem homogeneousCubicChartCoefficientMap_evaluation
    {T : Type w} [CommRing T] (σ : S →+* T) (a : Fin 3 → T)
    (hj : a j = 1) (hz : MvPolynomial.eval₂Hom σ a (MvPolynomial.map ρ F) = 0) :
    (homogeneousCubicChartEvaluation (MvPolynomial.map ρ F) (hF.map ρ) j σ a hj hz).comp
      (homogeneousCubicChartCoefficientMap ρ F hF j) =
    homogeneousCubicChartEvaluation F hF j (σ.comp ρ) a hj
      (by simpa only [MvPolynomial.eval₂Hom_map_hom] using! hz) := by
  apply homogeneousCubicChart_ringHom_ext F hF j
  · intro r
    simp only [RingHom.comp_apply,homogeneousCubicChartCoefficientMap_constant,
      homogeneousCubicChartEvaluation_constant]
  · intro i
    simp only [RingHom.comp_apply,homogeneousCubicChartCoefficientMap_coordinate,
      homogeneousCubicChartEvaluation_coordinate]
end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartCoefficientMap_constant
#print axioms VasiuICM.homogeneousCubicChartCoefficientMap_coordinate
#print axioms VasiuICM.homogeneousCubicChartCoefficientMap_evaluation

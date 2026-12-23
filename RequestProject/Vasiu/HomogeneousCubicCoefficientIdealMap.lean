import RequestProject.Vasiu.PolynomialCoordinateCoefficientLocalization
import RequestProject.Vasiu.HomogeneousCubicChartCoefficientMap
import RequestProject.Vasiu.HomogeneousCubicOverlapQuotient

/-! Coefficient change carries the literal cubic chart equation and ideal to
the same mapped cubic, and the quotient map agrees with the already checked
normalized-coordinate coefficient map. -/
noncomputable section
universe u v
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (ρ : R →+* S) (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)

theorem polynomialCoordinateCoefficientMap_constants (j : Fin 3) (r : R) :
    polynomialCoordinateCoefficientMap ρ j (homogeneousCoordinateAwayConstants (R := R) j r) =
      homogeneousCoordinateAwayConstants (R := S) j (ρ r) := by
  unfold polynomialCoordinateCoefficientMap homogeneousCoordinateAwayConstants fromZeroRingHom
  dsimp only [RingHom.comp_apply,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · exact MvPolynomial.map_C ρ r
  · exact map_one (MvPolynomial.map ρ)

theorem homogeneousCubicChartElement_coefficientMap (j : Fin 3) :
    polynomialCoordinateCoefficientMap ρ j (homogeneousCubicChartElement F hF j) =
      homogeneousCubicChartElement (MvPolynomial.map ρ F) (hF.map ρ) j := by
  unfold homogeneousCubicChartElement
  exact polynomialCoordinateCoefficientMap_mk ρ j 3 F _

theorem homogeneousCubicChartIdeal_coefficientMap (j : Fin 3) :
    (homogeneousCubicChartIdeal F hF j).map (polynomialCoordinateCoefficientMap ρ j) =
      homogeneousCubicChartIdeal (MvPolynomial.map ρ F) (hF.map ρ) j := by
  rw [homogeneousCubicChartIdeal,Ideal.map_span,Set.image_singleton,
    homogeneousCubicChartElement_coefficientMap]
  rfl

def homogeneousCubicChartCoefficientNative (j : Fin 3) :
    HomogeneousCubicChartRing F hF j →+*
      HomogeneousCubicChartRing (MvPolynomial.map ρ F) (hF.map ρ) j :=
  Ideal.quotientMap (homogeneousCubicChartIdeal (MvPolynomial.map ρ F) (hF.map ρ) j)
    (polynomialCoordinateCoefficientMap ρ j)
    (Ideal.map_le_iff_le_comap.mp (homogeneousCubicChartIdeal_coefficientMap ρ F hF j).le)

theorem homogeneousCubicChartCoefficientNative_eq (j : Fin 3) :
    homogeneousCubicChartCoefficientNative ρ F hF j =
      homogeneousCubicChartCoefficientMap ρ F hF j := by
  apply homogeneousCubicChart_ringHom_ext F hF j
  · intro r
    rw [homogeneousCubicChartCoefficientMap_constant]
    change Ideal.quotientMap _ _ _
      (Ideal.Quotient.mk _ (homogeneousCoordinateAwayConstants (R := R) j r)) = _
    rw [Ideal.quotientMap_mk,polynomialCoordinateCoefficientMap_constants]
    rfl
  · intro i
    rw [homogeneousCubicChartCoefficientMap_coordinate]
    change Ideal.quotientMap _ _ _
      (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)
        (polynomialCoordinateAwayRatio (R := R) j i)) = _
    rw [Ideal.quotientMap_mk,polynomialCoordinateAwayRatio,
      polynomialCoordinateCoefficientMap_mk]
    simp only [MvPolynomial.map_X] <;> rfl

theorem homogeneousCubicChartCoefficientMap_comp_mk (j : Fin 3) :
    (homogeneousCubicChartCoefficientMap ρ F hF j).comp
      (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)) =
    (Ideal.Quotient.mk (homogeneousCubicChartIdeal (MvPolynomial.map ρ F) (hF.map ρ) j)).comp
      (polynomialCoordinateCoefficientMap ρ j) := by
  rw [← homogeneousCubicChartCoefficientNative_eq]
  exact Ideal.quotientMap_comp_mk _

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateCoefficientMap_constants
#print axioms VasiuICM.homogeneousCubicChartIdeal_coefficientMap
#print axioms VasiuICM.homogeneousCubicChartCoefficientNative_eq
#print axioms VasiuICM.homogeneousCubicChartCoefficientMap_comp_mk

import RequestProject.Vasiu.HomogeneousCubicCoefficientIdealMap

/-! Actual coefficient change on the SAME cubic overlap quotient, with both
chart restriction squares. No reducedness or flatness is used. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (ρ : R →+* S) (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)

theorem homogeneousCubicOverlapIdeal_coefficientMap (i j : Fin 3) :
    (homogeneousCubicOverlapIdeal F hF i j).map
      (polynomialCoordinateOverlapCoefficientMap ρ i j) =
    homogeneousCubicOverlapIdeal (MvPolynomial.map ρ F) (hF.map ρ) i j := by
  unfold homogeneousCubicOverlapIdeal
  rw [Ideal.map_map]
  have he : (polynomialCoordinateOverlapCoefficientMap ρ i j).comp
      (homogeneousCoordinateOverlapLeft (R := R) i j) =
    (homogeneousCoordinateOverlapLeft (R := S) i j).comp
      (polynomialCoordinateCoefficientMap ρ i) := by
    apply RingHom.ext
    intro z
    exact polynomialCoordinateCoefficientMap_overlap_left ρ i j z
  rw [he,← Ideal.map_map,homogeneousCubicChartIdeal_coefficientMap]

def homogeneousCubicOverlapCoefficientMap (i j : Fin 3) :
    HomogeneousCubicOverlapRing F hF i j →+*
      HomogeneousCubicOverlapRing (MvPolynomial.map ρ F) (hF.map ρ) i j :=
  Ideal.quotientMap (homogeneousCubicOverlapIdeal (MvPolynomial.map ρ F) (hF.map ρ) i j)
    (polynomialCoordinateOverlapCoefficientMap ρ i j)
    (Ideal.map_le_iff_le_comap.mp (homogeneousCubicOverlapIdeal_coefficientMap ρ F hF i j).le)

theorem homogeneousCubicOverlapCoefficientMap_left (i j : Fin 3) :
    (homogeneousCubicOverlapCoefficientMap ρ F hF i j).comp
      (homogeneousCubicOverlapQuotientLeft F hF i j) =
    (homogeneousCubicOverlapQuotientLeft (MvPolynomial.map ρ F) (hF.map ρ) i j).comp
      (homogeneousCubicChartCoefficientMap ρ F hF i) := by
  rw [← homogeneousCubicChartCoefficientNative_eq]
  apply RingHom.ext
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [RingHom.comp_apply,homogeneousCubicOverlapCoefficientMap,
    homogeneousCubicOverlapQuotientLeft,homogeneousCubicChartCoefficientNative,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (polynomialCoordinateCoefficientMap_overlap_left ρ i j z)

theorem homogeneousCubicOverlapCoefficientMap_right (i j : Fin 3) :
    (homogeneousCubicOverlapCoefficientMap ρ F hF i j).comp
      (homogeneousCubicOverlapQuotientRight F hF i j) =
    (homogeneousCubicOverlapQuotientRight (MvPolynomial.map ρ F) (hF.map ρ) i j).comp
      (homogeneousCubicChartCoefficientMap ρ F hF j) := by
  rw [← homogeneousCubicChartCoefficientNative_eq]
  apply RingHom.ext
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [RingHom.comp_apply,homogeneousCubicOverlapCoefficientMap,
    homogeneousCubicOverlapQuotientRight,homogeneousCubicChartCoefficientNative,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (polynomialCoordinateCoefficientMap_overlap_right ρ i j z)

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapIdeal_coefficientMap
#print axioms VasiuICM.homogeneousCubicOverlapCoefficientMap_left
#print axioms VasiuICM.homogeneousCubicOverlapCoefficientMap_right

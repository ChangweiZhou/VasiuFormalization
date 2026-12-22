import RequestProject.Vasiu.HomogeneousCubicOverlapIdeals
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- ONE actual common overlap ideal, defined from the left chart image.
The checked overlap theorem identifies it exactly with the right image. -/
def homogeneousCubicOverlapIdeal {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :=
  (homogeneousCubicChartIdeal F hF i).map (homogeneousCoordinateOverlapLeft (R := R) i j)

abbrev HomogeneousCubicOverlapRing {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :=
  Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j) ⧸
      homogeneousCubicOverlapIdeal F hF i j

def homogeneousCubicOverlapQuotientLeft {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    HomogeneousCubicChartRing F hF i →+* HomogeneousCubicOverlapRing F hF i j :=
  Ideal.quotientMap (homogeneousCubicOverlapIdeal F hF i j)
    (homogeneousCoordinateOverlapLeft (R := R) i j) Ideal.le_comap_map

def homogeneousCubicOverlapQuotientRight {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    HomogeneousCubicChartRing F hF j →+* HomogeneousCubicOverlapRing F hF i j :=
  Ideal.quotientMap (homogeneousCubicOverlapIdeal F hF i j)
    (homogeneousCoordinateOverlapRight (R := R) i j) (by
      apply Ideal.map_le_iff_le_comap.mp
      exact (homogeneousCubicChartIdeal_overlap F hF i j).ge)

/-- Literal quotient square, not merely equality of spectra as point sets. -/
theorem homogeneousCubicOverlapQuotientLeft_comp_mk
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    (homogeneousCubicOverlapQuotientLeft F hF i j).comp
      (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF i)) =
    (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j)).comp
      (homogeneousCoordinateOverlapLeft (R := R) i j) :=
  Ideal.quotientMap_comp_mk _

theorem homogeneousCubicOverlapQuotientRight_comp_mk
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    (homogeneousCubicOverlapQuotientRight F hF i j).comp
      (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)) =
    (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j)).comp
      (homogeneousCoordinateOverlapRight (R := R) i j) :=
  Ideal.quotientMap_comp_mk _

theorem homogeneousCubicOverlapQuotientLeft_spec_square
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF i))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))) ≫
      Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapLeft (R := R) i j)) := by
  simpa only [CommRingCat.ofHom_comp,Spec.map_comp] using! congrArg
    (fun f => Spec.map (CommRingCat.ofHom f))
    (homogeneousCubicOverlapQuotientLeft_comp_mk F hF i j)

theorem homogeneousCubicOverlapQuotientRight_spec_square
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))) ≫
      Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapRight (R := R) i j)) := by
  simpa only [CommRingCat.ofHom_comp,Spec.map_comp] using! congrArg
    (fun f => Spec.map (CommRingCat.ofHom f))
    (homogeneousCubicOverlapQuotientRight_comp_mk F hF i j)

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapQuotientLeft_spec_square
#print axioms VasiuICM.homogeneousCubicOverlapQuotientRight_spec_square

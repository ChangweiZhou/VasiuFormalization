import RequestProject.Vasiu.HomogeneousCubicChartFactorization
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The two actual localization maps into the SAME degree-zero product chart. -/
def homogeneousCoordinateOverlapLeft {R : Type u} [CommRing R] (i j : Fin 3) :=
  awayMap (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    (MvPolynomial.isHomogeneous_X R j)
    (rfl : (MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j =
      MvPolynomial.X i * MvPolynomial.X j)

def homogeneousCoordinateOverlapRight {R : Type u} [CommRing R] (i j : Fin 3) :=
  awayMap (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    (MvPolynomial.isHomogeneous_X R i)
    (mul_comm (MvPolynomial.X i : MvPolynomial (Fin 3) R) (MvPolynomial.X j))

/-- The ratio Xj/Xi on the common product chart. -/
def homogeneousCoordinateOverlapUnit {R : Type u} [CommRing R] (i j : Fin 3) :=
  homogeneousCoordinateOverlapLeft (R := R) i j
    (Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j))

theorem homogeneousCoordinateOverlapUnit_isUnit
    {R : Type u} [CommRing R] (i j : Fin 3) :
    IsUnit (homogeneousCoordinateOverlapUnit (R := R) i j) := by
  letI := (homogeneousCoordinateOverlapLeft (R := R) i j).toAlgebra
  letI : IsLocalization.Away
      (Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i)
        (MvPolynomial.isHomogeneous_X R j))
      (Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j)) :=
    Away.isLocalization_mul (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j) rfl (by decide : (1 : ℕ) ≠ 0)
  exact IsLocalization.Away.algebraMap_isUnit
    (Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j))

/-- Actual chart equations differ by the cube of the actual invertible
coordinate ratio. Fraction equality is proved without reducedness or cancellation. -/
theorem homogeneousCubicChartElement_overlap
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (i j : Fin 3) :
    homogeneousCoordinateOverlapLeft (R := R) i j (homogeneousCubicChartElement F hF i) =
      (homogeneousCoordinateOverlapUnit (R := R) i j)^3 *
        homogeneousCoordinateOverlapRight (R := R) i j (homogeneousCubicChartElement F hF j) := by
  apply HomogeneousLocalization.val_injective _
  simp only [homogeneousCoordinateOverlapLeft,homogeneousCoordinateOverlapRight,
    homogeneousCoordinateOverlapUnit,homogeneousCubicChartElement,Away.isLocalizationElem,
    awayMap_mk,val_mul,val_pow,Away.val_mk,Localization.mk_mul,Localization.mk_pow,pow_one]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow]
  ring

/-- The two principal ideals have exactly the SAME image on the genuine
intersection chart. This is ideal equality, retaining nilpotents over arbitrary R. -/
theorem homogeneousCubicChartIdeal_overlap
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (i j : Fin 3) :
    (homogeneousCubicChartIdeal F hF i).map (homogeneousCoordinateOverlapLeft (R := R) i j) =
      (homogeneousCubicChartIdeal F hF j).map (homogeneousCoordinateOverlapRight (R := R) i j) := by
  rw [homogeneousCubicChartIdeal,homogeneousCubicChartIdeal,
    Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,
    homogeneousCubicChartElement_overlap]
  exact Ideal.span_singleton_mul_left_unit
    (IsUnit.pow 3 (homogeneousCoordinateOverlapUnit_isUnit (R := R) i j)) _

end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartIdeal_overlap

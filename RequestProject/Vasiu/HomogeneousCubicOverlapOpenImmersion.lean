import RequestProject.Vasiu.LocalizationQuotientMap
import RequestProject.Vasiu.HomogeneousCubicOverlapQuotient
import Mathlib.AlgebraicGeometry.OpenImmersion

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Explicit ideal equality permits the SAME quotient-localization theorem
with any propositionally equal target ideal and its actual quotient map. -/
theorem quotientMap_isLocalizationAway_of_eq
    {R : Type u} [CommRing R] (r : R)
    (S : Type v) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    (I : Ideal R) (J : Ideal S) (hJ : J = I.map (algebraMap R S))
    (hIJ : I ≤ J.comap (algebraMap R S)) :
    letI := (Ideal.quotientMap J (algebraMap R S) hIJ).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk I r) (S ⧸ J) := by
  subst J
  exact quotientMap_isLocalizationAway r S I

/-- The ACTUAL left cubic overlap quotient map induces an open immersion,
by quotient compatibility with the native ratio localization. -/
theorem homogeneousCubicOverlapQuotientLeft_isOpenImmersion
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (i j : Fin 3) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j))) := by
  let P := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)
  let Q := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j)
  let r : P := Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i)
    (MvPolynomial.isHomogeneous_X R j)
  letI : Algebra P Q := (homogeneousCoordinateOverlapLeft (R := R) i j).toAlgebra
  letI : IsLocalization.Away r Q := Away.isLocalization_mul
    (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j) rfl
    (by decide : (1 : ℕ) ≠ 0)
  letI := (homogeneousCubicOverlapQuotientLeft F hF i j).toAlgebra
  letI : IsLocalization.Away (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF i) r)
      (HomogeneousCubicOverlapRing F hF i j) :=
    quotientMap_isLocalizationAway r Q (homogeneousCubicChartIdeal F hF i)
  exact IsOpenImmersion.of_isLocalization
    (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF i) r)

/-- The right map lands in that SAME common quotient, using the checked
principal-ideal overlap equality rather than replacing it silently. -/
theorem homogeneousCubicOverlapQuotientRight_isOpenImmersion
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (i j : Fin 3) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j))) := by
  let P := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)
  let Q := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j)
  let r : P := Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R j)
    (MvPolynomial.isHomogeneous_X R i)
  letI : Algebra P Q := (homogeneousCoordinateOverlapRight (R := R) i j).toAlgebra
  letI : IsLocalization.Away r Q := Away.isLocalization_mul
    (MvPolynomial.isHomogeneous_X R j) (MvPolynomial.isHomogeneous_X R i)
    (mul_comm (MvPolynomial.X i : MvPolynomial (Fin 3) R) (MvPolynomial.X j))
    (by decide : (1 : ℕ) ≠ 0)
  have hJ : homogeneousCubicOverlapIdeal F hF i j =
      (homogeneousCubicChartIdeal F hF j).map (algebraMap P Q) :=
    homogeneousCubicChartIdeal_overlap F hF i j
  letI := (homogeneousCubicOverlapQuotientRight F hF i j).toAlgebra
  letI : IsLocalization.Away (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j) r)
      (HomogeneousCubicOverlapRing F hF i j) :=
    quotientMap_isLocalizationAway_of_eq r Q (homogeneousCubicChartIdeal F hF j)
      (homogeneousCubicOverlapIdeal F hF i j) hJ
      (Ideal.map_le_iff_le_comap.mp hJ.ge)
  exact IsOpenImmersion.of_isLocalization
    (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j) r)

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapQuotientLeft_isOpenImmersion
#print axioms VasiuICM.homogeneousCubicOverlapQuotientRight_isOpenImmersion

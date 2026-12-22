import RequestProject.Vasiu.HomogeneousCubicOverlapOpenImmersion
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual quotient squares of an away localization are cartesian after
Spec. The proof uses native localization pushout, not point-set arguments. -/
theorem quotientLocalization_spec_isPullback
    {R : Type u} [CommRing R] (r : R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    (I : Ideal R) (J : Ideal S) (hJ : J = I.map (algebraMap R S))
    (hIJ : I ≤ J.comap (algebraMap R S)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J (algebraMap R S) hIJ)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  letI := (Ideal.quotientMap J (algebraMap R S) hIJ).toAlgebra
  letI : IsLocalization ((Submonoid.powers r).map (Ideal.Quotient.mk I)) (S ⧸ J) := by
    simpa only [Submonoid.map_powers] using!
      quotientMap_isLocalizationAway_of_eq r S I J hJ hIJ
  have hp := CommRingCat.isPushout_of_isLocalization
    (Ideal.Quotient.mk I) (Ideal.Quotient.mk J)
    (Ideal.quotientMap_comp_mk hIJ).symm (Submonoid.powers r)
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ hp).flip

/-- The actual left cubic quotient overlap is the pullback of the original
chart closed immersion along the original homogeneous localization map. -/
theorem homogeneousCubicOverlapQuotientLeft_isPullback
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (i j : Fin 3) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF i j)))
      (Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapLeft (R := R) i j)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF i)))) := by
  let P := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)
  let Q := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j)
  let r : P := Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i)
    (MvPolynomial.isHomogeneous_X R j)
  letI : Algebra P Q := (homogeneousCoordinateOverlapLeft (R := R) i j).toAlgebra
  letI : IsLocalization.Away r Q := Away.isLocalization_mul
    (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j) rfl
    (by decide : (1 : ℕ) ≠ 0)
  exact quotientLocalization_spec_isPullback r Q (homogeneousCubicChartIdeal F hF i)
    (homogeneousCubicOverlapIdeal F hF i j) rfl Ideal.le_comap_map

/-- The right square uses the SAME common overlap quotient and the proved
ideal equality, so the two pullbacks are genuinely comparable. -/
theorem homogeneousCubicOverlapQuotientRight_isPullback
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (i j : Fin 3) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF i j)))
      (Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapRight (R := R) i j)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)))) := by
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
  exact quotientLocalization_spec_isPullback r Q (homogeneousCubicChartIdeal F hF j)
    (homogeneousCubicOverlapIdeal F hF i j) hJ (Ideal.map_le_iff_le_comap.mp hJ.ge)

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapQuotientLeft_isPullback
#print axioms VasiuICM.homogeneousCubicOverlapQuotientRight_isPullback

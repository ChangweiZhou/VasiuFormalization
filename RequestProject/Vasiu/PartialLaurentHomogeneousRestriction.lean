import RequestProject.Vasiu.PartialLaurentHomogeneousAwayMap
import RequestProject.Vasiu.PartialLaurentCoordinateRestriction

/-! The native homogeneous away-map agrees with literal Laurent exponent
inclusion. This is the algebraic restriction square for actual projective
coordinate overlaps. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {J K : Finset (Fin N)} (R : Type u) [CommRing R]

theorem partialLaurentDenominator_factor (hJK : J ⊆ K) :
    partialLaurentDenominator N K R =
      partialLaurentDenominator N J R * partialLaurentDenominator N (K \ J) R := by
  classical
  simp only [partialLaurentDenominator_eq_prod]
  rw [mul_comm]
  exact (Finset.prod_sdiff hJK).symm

def partialLaurentLocalizationRestriction (hJK : J ⊆ K) :
    Localization.Away (partialLaurentDenominator N J R) →+*
      Localization.Away (partialLaurentDenominator N K R) :=
  Localization.awayLift (algebraMap (MvPolynomial (Fin N) R) _)
    (partialLaurentDenominator N J R)
    (isUnit_of_dvd_unit (map_dvd _ ⟨_,partialLaurentDenominator_factor R hJK⟩)
      (IsLocalization.Away.algebraMap_isUnit (partialLaurentDenominator N K R)))

theorem partialLaurentLocalizationRestriction_square (hJK : J ⊆ K) :
    (partialLaurentCoordinateRestriction R hJK).toRingHom.comp
      (partialLaurentLocalizationEquiv N J R).toRingHom =
    (partialLaurentLocalizationEquiv N K R).toRingHom.comp
      (partialLaurentLocalizationRestriction R hJK) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (partialLaurentDenominator N J R))
  apply RingHom.ext
  intro p
  change partialLaurentCoordinateRestriction R hJK
    ((partialLaurentLocalizationEquiv N J R) (algebraMap _ _ p)) =
      (partialLaurentLocalizationEquiv N K R)
        (partialLaurentLocalizationRestriction R hJK (algebraMap _ _ p))
  simp only [partialLaurentLocalizationEquiv_algebraMap,partialLaurentLocalizationRestriction,
    Localization.awayLift,IsLocalization.Away.lift_eq]
  exact DFunLike.congr_fun (partialLaurentCoordinateRestriction_polynomial R hJK) p

theorem partialLaurentHomogeneousRestriction_square (hJK : J ⊆ K)
    (u : PartialLaurentHomogeneousAway N J R) :
    partialLaurentHomogeneousAwayMap N K R
      (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator_homogeneous N (K \ J) R)
        (partialLaurentDenominator_factor R hJK) u) =
      partialLaurentCoordinateRestriction R hJK (partialLaurentHomogeneousAwayMap N J R u) := by
  change (partialLaurentLocalizationEquiv N K R) (HomogeneousLocalization.val _) =
    partialLaurentCoordinateRestriction R hJK ((partialLaurentLocalizationEquiv N J R) u.val)
  rw [HomogeneousLocalization.val_awayMap]
  exact (RingHom.congr_fun (partialLaurentLocalizationRestriction_square R hJK) u.val).symm

end VasiuICM
#print axioms VasiuICM.partialLaurentLocalizationRestriction_square
#print axioms VasiuICM.partialLaurentHomogeneousRestriction_square

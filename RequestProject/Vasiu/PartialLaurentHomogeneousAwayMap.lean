import RequestProject.Vasiu.PartialLaurentWeightZeroDenominator
import RequestProject.Vasiu.PartialLaurentDenominatorProduct
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! The actual homogeneous coordinate localization embeds in the partial
Laurent ring; every image has integer weight zero. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

abbrev PartialLaurentHomogeneousAway := HomogeneousLocalization.Away
  (MvPolynomial.homogeneousSubmodule (Fin N) R) (partialLaurentDenominator N J R)

theorem partialLaurentDenominator_homogeneous :
    partialLaurentDenominator N J R ∈ MvPolynomial.homogeneousSubmodule (Fin N) R J.card := by
  apply MvPolynomial.isHomogeneous_monomial
  rw [partialLaurentDenominatorNat_eq_sum]
  simp

def partialLaurentHomogeneousAwayMap :
    PartialLaurentHomogeneousAway N J R →+* PartialLaurentRing N J R :=
  (partialLaurentLocalizationEquiv N J R).toRingHom.comp
    (algebraMap (PartialLaurentHomogeneousAway N J R)
      (Localization.Away (partialLaurentDenominator N J R)))

theorem partialLaurentHomogeneousAwayMap_injective :
    Function.Injective (partialLaurentHomogeneousAwayMap N J R) :=
  (partialLaurentLocalizationEquiv N J R).injective.comp
    (HomogeneousLocalization.val_injective _)

theorem partialLaurentHomogeneousAwayMap_mk_spec (n : ℕ) (p : MvPolynomial (Fin N) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin N) R (n • J.card)) :
    partialLaurentHomogeneousAwayMap N J R
      (HomogeneousLocalization.Away.mk _ (partialLaurentDenominator_homogeneous N J R) n p hp) *
      (partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R))^n =
        partialLaurentPolynomialMap N J R p := by
  have h := congrArg (partialLaurentLocalizationEquiv N J R)
    (IsLocalization.mk'_spec (Localization.Away (partialLaurentDenominator N J R)) p
      (⟨(partialLaurentDenominator N J R)^n,⟨n,rfl⟩⟩ :
        Submonoid.powers (partialLaurentDenominator N J R)))
  change (partialLaurentLocalizationEquiv N J R)
    (Localization.mk p ⟨(partialLaurentDenominator N J R)^n,⟨n,rfl⟩⟩) * _ = _
  rw [Localization.mk_eq_mk']
  simpa only [map_mul,AlgEquiv.commutes,show algebraMap (MvPolynomial (Fin N) R)
    (PartialLaurentRing N J R) = (partialLaurentPolynomialMap N J R).toRingHom from rfl,
    map_pow] using! h

theorem partialLaurentHomogeneousAwayMap_weightZero (f : PartialLaurentHomogeneousAway N J R) :
    partialLaurentHomogeneousAwayMap N J R f ∈ partialLaurentWeightComponent N J R 0 := by
  obtain ⟨n,p,hp,rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (partialLaurentDenominator_homogeneous N J R) f
  apply partialLaurent_weightZero_of_cleared N J R _ n
  rw [partialLaurentHomogeneousAwayMap_mk_spec]
  simpa only [smul_eq_mul,Nat.cast_mul] using!
    partialLaurentPolynomialMap_homogeneous N J R (n • J.card) p hp

end VasiuICM
#print axioms VasiuICM.partialLaurentHomogeneousAwayMap_injective
#print axioms VasiuICM.partialLaurentHomogeneousAwayMap_weightZero

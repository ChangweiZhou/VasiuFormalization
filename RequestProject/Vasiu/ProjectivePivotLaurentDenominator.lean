import RequestProject.Vasiu.ProjectiveIdealPivotLaurentGenerators

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

theorem projectivePivotToLaurent_awayMap (i : Fin N) (hi : i ∈ J)
    (z : Away (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i)) :
    (projectivePivotToLaurent N J R i hi z : PartialLaurentRing N J R) =
      partialLaurentHomogeneousAwayMap N J R
        (awayMap (MvPolynomial.homogeneousSubmodule (Fin N) R)
          (partialLaurentDenominator_homogeneous N (J \ {i}) R)
          (partialLaurentDenominator_pivot N J R i hi) z) := by
  have hs := congrArg (fun φ => φ.hom z)
    (Proj.awayMap_awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R)
      (partialLaurentDenominator_homogeneous N (J \ {i}) R)
      (partialLaurentDenominator_pivot N J R i hi))
  dsimp only at hs
  simp only [CommRingCat.hom_comp,RingHom.comp_apply] at hs
  change (polynomialProjectiveOverlapLaurentEquiv N J R ⟨i,hi⟩ _).val = _
  simp only [RingHom.comp_apply]
  rw [← hs,polynomialProjectiveOverlapLaurentEquiv_awayToSection]
  rfl

theorem partialLaurentPolynomialMap_pivot_isUnit (i : Fin N) (hi : i ∈ J) :
    IsUnit (partialLaurentPolynomialMap N J R (MvPolynomial.X i)) := by
  have h := partialLaurentPolynomialMap_denominator_isUnit N J R
  rw [partialLaurentDenominator_pivot N J R i hi,map_mul] at h
  exact ((Commute.all _ _).isUnit_mul_iff.mp h).1

/-- The actual restricted chart fraction has precisely its original
polynomial numerator after multiplication by the pivot power. -/
theorem projectivePivotToLaurent_denominator (i : Fin N) (hi : i ∈ J)
    (n : ℕ) (F : MvPolynomial (Fin N) R) (hF : F.IsHomogeneous n) :
    (partialLaurentPolynomialMap N J R (MvPolynomial.X i))^n *
      (projectivePivotToLaurent N J R i hi
        (finitePolynomialChartElement N R n F hF i) : PartialLaurentRing N J R) =
      partialLaurentPolynomialMap N J R F := by
  let g := partialLaurentDenominator N (J \ {i}) R
  have hgunit : IsUnit (partialLaurentPolynomialMap N J R g) := by
    have h := partialLaurentPolynomialMap_denominator_isUnit N J R
    rw [partialLaurentDenominator_pivot N J R i hi,map_mul] at h
    exact ((Commute.all _ _).isUnit_mul_iff.mp h).2
  have hraw : (projectivePivotToLaurent N J R i hi
      (finitePolynomialChartElement N R n F hF i) : PartialLaurentRing N J R) *
      (partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R))^n =
        partialLaurentPolynomialMap N J R (F*g^n) := by
    rw [projectivePivotToLaurent_awayMap]
    change (partialLaurentLocalizationEquiv N J R)
      (awayMap (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator_homogeneous N (J \ {i}) R)
        (partialLaurentDenominator_pivot N J R i hi)
        (finitePolynomialChartElement N R n F hF i)).val * _ = _
    rw [finitePolynomialChartElement,awayMap_mk,Away.val_mk,Localization.mk_eq_mk']
    have hs := congrArg (partialLaurentLocalizationEquiv N J R)
      (IsLocalization.mk'_spec (Localization.Away (partialLaurentDenominator N J R))
        (F*g^n) (⟨(partialLaurentDenominator N J R)^n,⟨n,rfl⟩⟩ :
          Submonoid.powers (partialLaurentDenominator N J R)))
    simpa only [map_mul,partialLaurentLocalizationEquiv_algebraMap,map_pow] using! hs
  rw [partialLaurentDenominator_pivot N J R i hi,map_mul,mul_pow,map_mul,map_pow] at hraw
  apply (hgunit.pow n).mul_right_cancel
  calc
    _ = (projectivePivotToLaurent N J R i hi
        (finitePolynomialChartElement N R n F hF i) : PartialLaurentRing N J R) *
        ((partialLaurentPolynomialMap N J R (MvPolynomial.X i))^n *
          (partialLaurentPolynomialMap N J R g)^n) := by ring
    _ = _ := hraw

end VasiuICM
#print axioms VasiuICM.projectivePivotToLaurent_awayMap
#print axioms VasiuICM.partialLaurentPolynomialMap_pivot_isUnit
#print axioms VasiuICM.projectivePivotToLaurent_denominator

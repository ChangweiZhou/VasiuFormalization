import RequestProject.Vasiu.PolynomialProjectiveOverlapLaurentEquiv
import RequestProject.Vasiu.PartialLaurentHomogeneousRestriction

/-! The actual presheaf restriction between standard projective coordinate
overlaps is literal exponent inclusion under the constructed section-ring
comparisons. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {J K : Finset (Fin N)} (R : Type u) [CommRing R]

theorem polynomialProjectiveOverlapLaurent_restriction (hJK : J ⊆ K)
    (hJ : J.Nonempty) (hK : K.Nonempty)
    (s : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R) (partialLaurentDenominator N J R))) :
    (polynomialProjectiveOverlapLaurentEquiv N K R hK
      ((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
        (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_factor R hJK⟩)).op s)).val =
      partialLaurentCoordinateRestriction R hJK
        (polynomialProjectiveOverlapLaurentEquiv N J R hJ s).val := by
  let e := (Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N J R) (partialLaurentDenominator_homogeneous N J R)
    (Finset.card_pos.mpr hJ)).commRingCatIsoToRingEquiv
  obtain ⟨u,rfl⟩ := e.surjective s
  have hs := congrArg (fun φ => φ.hom u)
    (Proj.awayMap_awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R)
      (partialLaurentDenominator_homogeneous N (K \ J) R)
      (partialLaurentDenominator_factor R hJK))
  dsimp only at hs
  simp only [CommRingCat.hom_comp,RingHom.comp_apply] at hs
  change (polynomialProjectiveOverlapLaurentEquiv N K R hK
    (((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map _)
      ((Proj.awayToSection _ (partialLaurentDenominator N J R)) u))).val = _
  rw [← hs,polynomialProjectiveOverlapLaurentEquiv_awayToSection]
  change partialLaurentHomogeneousAwayMap N K R _ =
    partialLaurentCoordinateRestriction R hJK
      (polynomialProjectiveOverlapLaurentEquiv N J R hJ
        ((Proj.awayToSection _ (partialLaurentDenominator N J R)) u)).val
  rw [polynomialProjectiveOverlapLaurentEquiv_awayToSection]
  exact partialLaurentHomogeneousRestriction_square R hJK u

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveOverlapLaurent_restriction

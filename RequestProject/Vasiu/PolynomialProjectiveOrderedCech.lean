import RequestProject.Vasiu.OrderedLaurentFaceDifferential
import RequestProject.Vasiu.PolynomialProjectiveOverlapLaurentRestriction

/-! Finite ordered Cech terms of the ACTUAL polynomial projective structure
sheaf, with the literal restriction differential and the constructed Laurent
comparison. The terms start at one coordinate (Cech degree zero); no empty
coordinate chart or twisted sheaf is substituted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]

abbrev PolynomialProjectiveCechTerm (q : ℕ) :=
  ∀ S : OrderedLaurentIndex N (q+1),
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator N (orderedLaurentCoordinateSet S) R))

def polynomialProjectiveCechDifferential {q : ℕ} (s : PolynomialProjectiveCechTerm N R q) :
    PolynomialProjectiveCechTerm N R (q+1) := fun S =>
  ∑ j : Fin (q+2), (-1 : ℤ)^j.val •
    ((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
      (homOfLE (Proj.basicOpen_mono _ _ _
        ⟨_,partialLaurentDenominator_factor R (orderedLaurentCoordinateSet_face_subset S j)⟩)).op)
        (s (orderedLaurentFace S j))

def polynomialProjectiveOverlapLaurentAddHom (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator N J R)) →+ PartialLaurentRing N J R :=
  (partialLaurentWeightComponent N J R 0).subtype.toAddMonoidHom.comp
    (polynomialProjectiveOverlapLaurentEquiv N J R hJ).toAddMonoidHom

def polynomialProjectiveCechToLaurent {q : ℕ} (s : PolynomialProjectiveCechTerm N R q)
    (S : OrderedLaurentIndex N (q+1)) : PartialLaurentRing N (orderedLaurentCoordinateSet S) R :=
  polynomialProjectiveOverlapLaurentAddHom N R (orderedLaurentCoordinateSet S)
    (orderedLaurentCoordinateSet_nonempty S) (s S)

theorem polynomialProjectiveCechToLaurent_weightZero {q : ℕ}
    (s : PolynomialProjectiveCechTerm N R q) (S : OrderedLaurentIndex N (q+1)) :
    polynomialProjectiveCechToLaurent N R s S ∈
      partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0 :=
  (polynomialProjectiveOverlapLaurentEquiv N (orderedLaurentCoordinateSet S) R
    (orderedLaurentCoordinateSet_nonempty S) (s S)).property

theorem polynomialProjectiveCechToLaurent_differential {q : ℕ}
    (s : PolynomialProjectiveCechTerm N R q) (S : OrderedLaurentIndex N (q+2)) :
    polynomialProjectiveCechToLaurent N R (polynomialProjectiveCechDifferential N R s) S =
      orderedLaurentDifferential R (polynomialProjectiveCechToLaurent N R s) S := by
  change polynomialProjectiveOverlapLaurentAddHom N R _ _ (∑ j : Fin (q+2), _) = ∑ j : Fin (q+2), _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul]
  congr 1
  exact polynomialProjectiveOverlapLaurent_restriction R
    (orderedLaurentCoordinateSet_face_subset S j)
    (orderedLaurentCoordinateSet_nonempty (orderedLaurentFace S j))
    (orderedLaurentCoordinateSet_nonempty S) (s (orderedLaurentFace S j))

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveCechToLaurent_weightZero
#print axioms VasiuICM.polynomialProjectiveCechToLaurent_differential

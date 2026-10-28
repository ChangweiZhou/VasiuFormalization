import RequestProject.Vasiu.PolynomialProjectiveOrderedCech
import RequestProject.Vasiu.OrderedLaurentAlternatingDifferential

/-! The actual finite ordered structure-sheaf restriction differential squares
to zero, via the constructed injective section/Laurent comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]

def polynomialProjectiveCechWeightZeroEquiv (q : ℕ) :
    PolynomialProjectiveCechTerm N R q ≃+
      (∀ S : OrderedLaurentIndex N (q+1),
        partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0) :=
  AddEquiv.piCongrRight fun S =>
    (polynomialProjectiveOverlapLaurentEquiv N (orderedLaurentCoordinateSet S) R
      (orderedLaurentCoordinateSet_nonempty S)).toAddEquiv

theorem polynomialProjectiveCechToLaurent_injective (q : ℕ) :
    Function.Injective (polynomialProjectiveCechToLaurent N R (q := q)) := by
  intro s t h
  funext S
  apply (polynomialProjectiveOverlapLaurentEquiv N (orderedLaurentCoordinateSet S) R
    (orderedLaurentCoordinateSet_nonempty S)).injective
  apply Subtype.ext
  exact congrFun h S

@[simp] theorem polynomialProjectiveCechToLaurent_zero (q : ℕ)
    (S : OrderedLaurentIndex N (q+1)) :
    polynomialProjectiveCechToLaurent N R (0 : PolynomialProjectiveCechTerm N R q) S = 0 :=
  map_zero (polynomialProjectiveOverlapLaurentAddHom N R _ _)

theorem polynomialProjectiveCechDifferential_sq {q : ℕ}
    (s : PolynomialProjectiveCechTerm N R q) :
    polynomialProjectiveCechDifferential N R (polynomialProjectiveCechDifferential N R s) = 0 := by
  apply polynomialProjectiveCechToLaurent_injective N R (q+2)
  funext S
  rw [polynomialProjectiveCechToLaurent_differential,polynomialProjectiveCechToLaurent_zero]
  have hd : polynomialProjectiveCechToLaurent N R (polynomialProjectiveCechDifferential N R s) =
      orderedLaurentDifferential R (polynomialProjectiveCechToLaurent N R s) :=
    funext (polynomialProjectiveCechToLaurent_differential N R s)
  rw [hd]
  exact orderedLaurentDifferential_sq R _ S

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveCechDifferential_sq

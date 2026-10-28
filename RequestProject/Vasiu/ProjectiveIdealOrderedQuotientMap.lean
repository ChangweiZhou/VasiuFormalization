import RequestProject.Vasiu.ProjectiveIdealOrderedCech

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)


local instance quotientCommRing (J : Finset (Fin N)) (hJ : J.Nonempty) :
    CommRing (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.commRing (projectiveIdealLaurentOverlap N J R I hJ)

local instance quotientAlgebra (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Algebra R (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.algebra R

local instance quotientModule (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Module R (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  (quotientAlgebra N R I J hJ).toModule

local instance quotientTermModule (q : ℕ) :
    Module R (ProjectiveIdealQuotientCechTerm N R I q) :=
  Pi.module (OrderedLaurentIndex N (q+1))
    (fun S => ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)) R

/-- The initial cochain map is literally quotient-mk on every actual
weight-zero chart, not a separately selected surjection. -/
def projectiveIdealOrderedQuotientMap (q : ℕ) :
    OrderedLaurentWeightTerm R N (q+1) 0 →ₗ[R] ProjectiveIdealQuotientCechTerm N R I q :=
  LinearMap.pi (fun S =>
    (Ideal.Quotient.mkₐ R (projectiveIdealLaurentOverlap N (orderedLaurentCoordinateSet S) R I
      (orderedLaurentCoordinateSet_nonempty S))).toLinearMap.comp (LinearMap.proj S))

theorem projectiveIdealOrderedQuotientMap_surjective (q : ℕ) :
    Function.Surjective (projectiveIdealOrderedQuotientMap N R I q) := by
  intro y
  choose s hs using fun S => Ideal.Quotient.mk_surjective (y S)
  exact ⟨s,funext hs⟩

theorem orderedLaurentWeightDifferential_zero_literal (m : ℕ)
    (s : OrderedLaurentWeightTerm R N m 0) (S : OrderedLaurentIndex N (m+1)) :
    orderedLaurentWeightDifferential R N m 0 s S =
      ∑ j : Fin (m+1), (-1 : ℤ)^j.val •
        partialLaurentWeightZeroRestriction R (orderedLaurentCoordinateSet_face_subset S j)
          (s (orderedLaurentFace S j)) := by
  apply Subtype.ext
  change orderedLaurentDifferential R (fun T => (s T).val) S = _
  simp only [orderedLaurentDifferential,Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact (map_zsmul (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0).subtype.toAddMonoidHom
    ((-1 : ℤ)^j.val)
    (partialLaurentWeightZeroRestriction R (orderedLaurentCoordinateSet_face_subset S j)
      (s (orderedLaurentFace S j)))).symm

/-- Actual signed restriction differentials commute with the same quotient
map. This does not infer finiteness of the quotient kernel. -/
theorem projectiveIdealOrderedQuotientMap_differential (q : ℕ)
    (s : OrderedLaurentWeightTerm R N (q+1) 0) :
    projectiveIdealOrderedQuotientMap N R I (q+1)
      (orderedLaurentWeightDifferential R N (q+1) 0 s) =
      projectiveIdealQuotientCechDifferential N R I
        (projectiveIdealOrderedQuotientMap N R I q s) := by
  funext S
  let π := Ideal.Quotient.mk (projectiveIdealLaurentOverlap N (orderedLaurentCoordinateSet S) R I
    (orderedLaurentCoordinateSet_nonempty S))
  change π (orderedLaurentWeightDifferential R N (q+1) 0 s S) = ∑ j : Fin (q+2), _
  rw [orderedLaurentWeightDifferential_zero_literal,map_sum π]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul π]
  congr 1

end VasiuICM
#print axioms VasiuICM.projectiveIdealOrderedQuotientMap_surjective
#print axioms VasiuICM.orderedLaurentWeightDifferential_zero_literal
#print axioms VasiuICM.projectiveIdealOrderedQuotientMap_differential

import RequestProject.Vasiu.ProjectiveIdealLaurentInclusionQuotient

/-! The CANONICAL original-ideal quotient transitions commute with the
actual Laurent chart restrictions and the ordered Cech differential. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (R : Type u) [CommRing R]
variable {I J : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData}

theorem projectiveIdealLaurentInclusionQuotient_restriction (h : I ≤ J)
    {S T : Finset (Fin N)} (hST : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : ProjectiveIdealLaurentQuotient N R I S hS) :
    projectiveIdealLaurentInclusionQuotient N R h T hT
      (projectiveIdealLaurentQuotientRestriction R I hST hS hT x) =
      projectiveIdealLaurentQuotientRestriction R J hST hS hT
        (projectiveIdealLaurentInclusionQuotient N R h S hS x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem projectiveIdealQuotientCechInclusionMap_differential (h : I ≤ J) (q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    projectiveIdealQuotientCechInclusionMap N R h (q+1)
        (projectiveIdealQuotientCechDifferential N R I s) =
      projectiveIdealQuotientCechDifferential N R J
        (projectiveIdealQuotientCechInclusionMap N R h q s) := by
  funext S
  rw [projectiveIdealQuotientCechInclusionMap_canonical]
  change projectiveIdealLaurentInclusionQuotient N R h
      (orderedLaurentCoordinateSet S) (orderedLaurentCoordinateSet_nonempty S)
      (∑ j : Fin (q+2), _) = ∑ j : Fin (q+2), _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul,projectiveIdealQuotientCechInclusionMap_canonical]
  congr 1
  exact projectiveIdealLaurentInclusionQuotient_restriction R h
    (orderedLaurentCoordinateSet_face_subset S j)
    (orderedLaurentCoordinateSet_nonempty (orderedLaurentFace S j))
    (orderedLaurentCoordinateSet_nonempty S) (s (orderedLaurentFace S j))

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurentInclusionQuotient_restriction
#print axioms VasiuICM.projectiveIdealQuotientCechInclusionMap_differential

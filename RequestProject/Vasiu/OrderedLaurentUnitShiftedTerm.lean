import RequestProject.Vasiu.PartialLaurentUnitAugmentationComparison
import RequestProject.Vasiu.OrderedLaurentShiftedMatrixCochain

noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)

/-- Literal evaluation of the unique rank-one coordinate on every overlap. -/
def orderedLaurentUnitShiftedTermEquiv (n : ℤ) (m : ℕ) :
    OrderedLaurentShiftedTerm R N (fun _ : Unit => 0) n m ≃ₗ[R]
      OrderedLaurentWeightTerm R N m n :=
  LinearEquiv.piCongrRight fun S =>
    partialLaurentUnitShiftedWeightEquiv R N (orderedLaurentCoordinateSet S) n

theorem orderedLaurentUnitShiftedTermEquiv_differential (n : ℤ) (m : ℕ)
    (s : OrderedLaurentShiftedTerm R N (fun _ : Unit => 0) n m) :
    orderedLaurentUnitShiftedTermEquiv R N n (m+1)
      (orderedLaurentShiftedDifferential R N (fun _ : Unit => 0) n m s) =
      orderedLaurentWeightDifferential R N m n (orderedLaurentUnitShiftedTermEquiv R N n m s) := by
  funext S
  apply Subtype.ext
  exact orderedLaurentShiftedDifferential_coordinate R N (fun _ : Unit => 0) n m s S ()

/-- The SAME localized polynomial augmentation matrix becomes the scalar
augmentation pointwise under the actual rank-one identification. -/
theorem orderedLaurentUnitAugmentation_comparison (k : ℕ)
    (d : Fin k → ℤ) (F : Fin k → MvPolynomial (Fin N) R)
    (hF : ∀ j, F j ∈ polynomialIntegralPiece (Fin N) R (d j)) (n : ℤ) (m : ℕ)
    (s : OrderedLaurentShiftedTerm R N d n m) (S : OrderedLaurentIndex N m) :
    orderedLaurentUnitShiftedTermEquiv R N n m
      (orderedLaurentShiftedMatrixTerm R N d (fun _ : Unit => 0)
        (polynomialFiniteAugmentationMatrix R N k F)
        (polynomialFiniteAugmentationMatrix_homogeneous R N k d F hF) n m s) S =
      partialLaurentAugmentationDegreeMap N (orderedLaurentCoordinateSet S) R d F hF n (s S) := by
  exact LinearMap.congr_fun
    (partialLaurentUnitAugmentationDegree_comparison R N (orderedLaurentCoordinateSet S)
      k d F hF n) (s S)

end VasiuICM
#print axioms VasiuICM.orderedLaurentUnitShiftedTermEquiv_differential
#print axioms VasiuICM.orderedLaurentUnitAugmentation_comparison

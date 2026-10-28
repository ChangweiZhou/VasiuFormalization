import RequestProject.Vasiu.PartialLaurentShiftedWeightExact
import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear

/-! The same polynomial matrix commutes with actual coordinate restrictions,
including its literal R-linear fixed-weight restrictions. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (R : Type u) [CommRing R] {N : ℕ} {J K : Finset (Fin N)}
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem partialLaurentFiniteMatrix_restriction (hJK : J ⊆ K)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (x : ι → PartialLaurentRing N J R) (k : κ) :
    partialLaurentCoordinateRestriction R hJK
      (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
        (PartialLaurentRing N J R) f x k) =
    finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
      (PartialLaurentRing N K R) f
      (fun j => partialLaurentCoordinateRestriction R hJK (x j)) k := by
  simp only [finiteMatrixCoefficientMap_apply, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact DFunLike.congr_fun (partialLaurentCoordinateRestriction_polynomial R hJK)
    (f (Pi.basisFun (MvPolynomial (Fin N) R) ι j) k)

def partialLaurentShiftedWeightRestriction (hJK : J ⊆ K)
    (d : ι → ℤ) (n : ℤ) :
    partialLaurentShiftedWeight N J R d n →ₗ[R]
      partialLaurentShiftedWeight N K R d n :=
  LinearMap.codRestrict _
    ((LinearMap.compLeft (partialLaurentCoordinateRestriction R hJK).toLinearMap ι).comp
      (partialLaurentShiftedWeight N J R d n).subtype)
    (fun x j => partialLaurentCoordinateRestriction_weight R hJK (n-d j)
      (x.val j) (x.property j))

@[simp] theorem partialLaurentShiftedWeightRestriction_apply (hJK : J ⊆ K)
    (d : ι → ℤ) (n : ℤ) (x : partialLaurentShiftedWeight N J R d n) (j : ι) :
    (partialLaurentShiftedWeightRestriction R hJK d n x).val j =
      partialLaurentCoordinateRestriction R hJK (x.val j) := rfl

theorem partialLaurentShiftedMatrixDegree_restriction (hJK : J ⊆ K)
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) :
    (partialLaurentShiftedWeightRestriction R hJK e n).comp
      (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n) =
    (partialLaurentShiftedMatrixDegreeMap N K R d e f hf n).comp
      (partialLaurentShiftedWeightRestriction R hJK d n) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext k
  exact partialLaurentFiniteMatrix_restriction R hJK f x.val k

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_restriction

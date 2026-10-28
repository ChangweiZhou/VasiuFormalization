import RequestProject.Vasiu.PartialLaurentPolynomialIntegralHomogeneity
import RequestProject.Vasiu.FiniteMatrixCoefficientLocalization
import RequestProject.Vasiu.FiniteShiftedFreeGradedAction

noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem polynomialShiftedFree_basis_mem (d : ι → ℤ) (j : ι) :
    Pi.basisFun (MvPolynomial (Fin N) R) ι j ∈
      shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d (d j) := by
  classical
  intro k
  rw [Pi.basisFun_apply,Pi.single_apply]
  split_ifs with h
  · subst k
    rw [sub_self]
    exact SetLike.one_mem_graded (MvPolynomial.homogeneousSubmodule (Fin N) R)
  · exact zero_mem _

/-- The SAME coefficient-localized finite matrix preserves the literal Laurent weights. -/
theorem partialLaurentFiniteMatrix_homogeneous
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (x : ι → PartialLaurentRing N J R)
    (hx : x ∈ shiftedFreePiece (partialLaurentWeightComponent N J R) d n) :
    finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) f x ∈
      shiftedFreePiece (partialLaurentWeightComponent N J R) e n := by
  classical
  intro k
  rw [finiteMatrixCoefficientMap_apply]
  apply Submodule.sum_mem
  intro j hj
  have hc := partialLaurentPolynomialMap_integral_homogeneous N J R (d j-e k)
    (f (Pi.basisFun (MvPolynomial (Fin N) R) ι j) k)
    (hf (d j) _ (polynomialShiftedFree_basis_mem N R d j) k)
  have hm := SetLike.GradedMul.mul_mem (hx j) hc
  have heq : (n-d j)+(d j-e k) = n-e k := by
    rw [← add_sub_assoc,sub_add_cancel]
  exact (congrArg (fun t : ℤ =>
    x j * algebraMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R)
      (f (Pi.basisFun (MvPolynomial (Fin N) R) ι j) k) ∈
      partialLaurentWeightComponent N J R t) heq).mp hm

end VasiuICM
#print axioms VasiuICM.partialLaurentFiniteMatrix_homogeneous

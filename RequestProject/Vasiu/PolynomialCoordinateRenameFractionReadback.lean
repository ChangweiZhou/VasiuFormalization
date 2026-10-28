import RequestProject.Vasiu.PolynomialCoordinateOverlapRenameCore

/-! Exact typed fraction readbacks avoid underdetermined Away.map degree
metavariables in the coordinate-overlap squares. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {τ : Type w} (R : Type u) [CommRing R]

theorem polynomialCoordinateRenameEquiv_mk (e : σ ≃ τ) (i : σ) (n : ℕ)
    (a : MvPolynomial σ R) (ha : a ∈ MvPolynomial.homogeneousSubmodule σ R (n • 1)) :
    polynomialCoordinateRenameEquiv R e i
      (Away.mk _ (MvPolynomial.isHomogeneous_X R i) n a ha) =
    Away.mk _ (MvPolynomial.isHomogeneous_X R (e i)) n (MvPolynomial.rename e a)
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous ha) := by
  unfold polynomialCoordinateRenameEquiv Away.mk
  rw [homogeneousLocalizationGradedEquiv_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · change MvPolynomial.rename e ((MvPolynomial.X i)^n) = (MvPolynomial.X (e i))^n
    simp only [map_pow,MvPolynomial.rename_X]

theorem polynomialCoordinateOverlapRenameEquiv_mk (e : σ ≃ τ) (i j : σ) (n : ℕ)
    (a : MvPolynomial σ R) (ha : a ∈ MvPolynomial.homogeneousSubmodule σ R (n • (1+1))) :
    polynomialCoordinateOverlapRenameEquiv R e i j
      (Away.mk _ (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X R i)
        (MvPolynomial.isHomogeneous_X R j)) n a ha) =
    Away.mk _ (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X R (e i))
      (MvPolynomial.isHomogeneous_X R (e j))) n (MvPolynomial.rename e a)
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous ha) := by
  unfold polynomialCoordinateOverlapRenameEquiv Away.mk
  rw [homogeneousLocalizationGradedEquiv_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · change MvPolynomial.rename e ((MvPolynomial.X i * MvPolynomial.X j)^n) =
      (MvPolynomial.X (e i) * MvPolynomial.X (e j))^n
    simp only [map_pow,map_mul,MvPolynomial.rename_X]

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateRenameEquiv_mk
#print axioms VasiuICM.polynomialCoordinateOverlapRenameEquiv_mk

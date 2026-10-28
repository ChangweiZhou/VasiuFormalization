import RequestProject.Vasiu.PolynomialSpecCoordinatesToProj

/-! Exact inverse images for the literal affine coordinate map. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]
variable {C : Type (max u v)} [CommRing C]

theorem polynomialSpecCoordinatesToProj_preimage
    (ρ : R →+* C) (a : σ → C) (j : σ) (hj : a j = 1) (i : σ) :
    polynomialSpecCoordinatesToProj ρ a j (show IsUnit (a j) from by rw [hj]; exact isUnit_one) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) =
        PrimeSpectrum.basicOpen (a i) := by
  rw [polynomialSpecCoordinatesToProj_eq_native ρ a j hj,
    polynomialCoordinatesToProj_preimage]
  exact basicOpen_eq_of_affine (R := CommRingCat.of C) (a i)

end VasiuICM
#print axioms VasiuICM.polynomialSpecCoordinatesToProj_preimage

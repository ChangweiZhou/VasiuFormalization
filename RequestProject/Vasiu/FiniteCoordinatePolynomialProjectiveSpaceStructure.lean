import RequestProject.Vasiu.PolynomialCoordinateAwayGeneration
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The actual structural map of polynomial projective space and its
coefficient/degree-zero isomorphism, over arbitrary rings. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable (σ : Type) (R : Type u) [CommRing R]

theorem polynomial_degreeZero_eq_constant (b : MvPolynomial σ R) :
    b ∈ MvPolynomial.homogeneousSubmodule σ R 0 ↔ b = MvPolynomial.C (MvPolynomial.coeff 0 b) := by
  rw [MvPolynomial.mem_homogeneousSubmodule,← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C]

theorem polynomial_degreeZero_algebraMap_bijective :
    Function.Bijective (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0)) := by
  refine ⟨?_,?_⟩
  · intro r s h
    exact MvPolynomial.C_injective σ R (congrArg Subtype.val h)
  · intro b
    refine ⟨MvPolynomial.coeff 0 b.1,Subtype.ext ?_⟩
    exact ((polynomial_degreeZero_eq_constant σ R b.1).mp b.2).symm

def polynomialDegreeZeroEquiv : R ≃+* (MvPolynomial.homogeneousSubmodule σ R 0) :=
  RingEquiv.ofBijective (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0))
    (polynomial_degreeZero_algebraMap_bijective σ R)

def polynomialProjectiveSpaceToSpec :
    Proj (MvPolynomial.homogeneousSubmodule σ R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule σ R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0)))

instance polynomialDegreeZero_SpecMap_isIso :
    IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0)))) := by
  haveI : IsIso (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0))) :=
    (polynomialDegreeZeroEquiv σ R).toCommRingCatIso.isIso_hom
  infer_instance

theorem polynomialProjectiveSpace_chart_structure (j : σ) :
    Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X R j) one_pos ≫ polynomialProjectiveSpaceToSpec σ R =
      Spec.map (CommRingCat.ofHom (polynomialCoordinateAwayConstants (R := R) j)) := by
  rw [polynomialProjectiveSpaceToSpec,← Category.assoc,Proj.awayι_toSpecZero,← Spec.map_comp]
  rfl

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.polynomial_degreeZero_algebraMap_bijective
#print axioms VasiuICM.FiniteCoordinate.polynomialProjectiveSpace_chart_structure

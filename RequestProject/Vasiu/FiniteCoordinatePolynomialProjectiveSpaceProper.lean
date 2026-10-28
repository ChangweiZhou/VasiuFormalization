import RequestProject.Vasiu.FiniteCoordinateOptionProjectiveChartSpecEmbedding
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.FiniteType

/-! Finite-variable polynomial projective space is proper over its literal
coefficient ring. Its actual standard polynomial chart is quasi-compact. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable (σ : Type) (R : Type u) [CommRing R] [Finite σ]

instance polynomialProjectiveSpaceToSpec_isProper :
    IsProper (polynomialProjectiveSpaceToSpec σ R) := by
  letI : IsScalarTower R (MvPolynomial.homogeneousSubmodule σ R 0)
      (MvPolynomial σ R) := IsScalarTower.of_algebraMap_eq (R := R)
      (S := MvPolynomial.homogeneousSubmodule σ R 0) (A := MvPolynomial σ R)
      (fun _ => rfl)
  letI : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule σ R 0)
      (MvPolynomial σ R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R
      (MvPolynomial.homogeneousSubmodule σ R 0) (MvPolynomial σ R)
  unfold polynomialProjectiveSpaceToSpec
  infer_instance

instance optionChartSpecι_quasiCompact (ι : Type) [Finite ι] :
    QuasiCompact (optionChartSpecι ι R) := by
  haveI : QuasiCompact (optionChartSpecι ι R ≫
      polynomialProjectiveSpaceToSpec (Option ι) R) := by
    rw [optionChartSpecι_structure]
    infer_instance
  exact QuasiCompact.of_comp (optionChartSpecι ι R)
    (polynomialProjectiveSpaceToSpec (Option ι) R)

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.polynomialProjectiveSpaceToSpec_isProper
#print axioms VasiuICM.FiniteCoordinate.optionChartSpecι_quasiCompact

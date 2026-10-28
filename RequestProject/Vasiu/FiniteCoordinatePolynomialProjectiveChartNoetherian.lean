import RequestProject.Vasiu.PolynomialProjectiveSpaceProper
import Mathlib.RingTheory.GradedAlgebra.Noetherian

noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra

theorem polynomialProjectiveChart_isNoetherian
    (R : Type u) (ι : Type) [CommRing R] [IsNoetherianRing R] [Finite ι] (i : ι) :
    IsNoetherianRing (Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule ι R
  letI : IsScalarTower R (𝒜 0) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := 𝒜 0) (A := MvPolynomial ι R) (fun _ => rfl)
  letI : Algebra.FiniteType (𝒜 0) (MvPolynomial ι R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (𝒜 0) (MvPolynomial ι R)
  letI : IsNoetherianRing (𝒜 0) := inferInstance
  letI : Algebra.FiniteType (𝒜 0) (Away 𝒜 (MvPolynomial.X i)) :=
    Away.finiteType (MvPolynomial.X i) 1 (MvPolynomial.isHomogeneous_X R i)
  exact Algebra.FiniteType.isNoetherianRing (𝒜 0) _

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.polynomialProjectiveChart_isNoetherian

import RequestProject.Vasiu.PolynomialCoordinateAwayEvaluation
import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveSpaceProper
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! An actual closed section of the one-coordinate polynomial projective
space. This supplies the empty-product base case without assuming a Proj iso. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R]

def polynomialProjectiveUnitSection :
    Spec (.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule Unit R) :=
  Spec.map (CommRingCat.ofHom
    (polynomialCoordinateAwayEvaluation (RingHom.id R) (fun _ : Unit => (1 : R)) () isUnit_one)) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule Unit R) (MvPolynomial.X ())
        (MvPolynomial.isHomogeneous_X R ()) one_pos

theorem polynomialProjectiveUnitSection_structure :
    polynomialProjectiveUnitSection R ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec Unit R = 𝟙 (Spec (.of R)) := by
  rw [polynomialProjectiveUnitSection,Category.assoc,
    FiniteCoordinate.polynomialProjectiveSpace_chart_structure,← Spec.map_comp]
  have h : (polynomialCoordinateAwayEvaluation (RingHom.id R)
      (fun _ : Unit => (1 : R)) () isUnit_one).comp
        (polynomialCoordinateAwayConstants (R := R) ()) = RingHom.id R := by
    ext r
    exact polynomialCoordinateAwayEvaluation_constant (RingHom.id R)
      (fun _ : Unit => (1 : R)) () isUnit_one r
  change Spec.map (CommRingCat.ofHom
    ((polynomialCoordinateAwayEvaluation (RingHom.id R) (fun _ : Unit => (1 : R)) () isUnit_one).comp
      (polynomialCoordinateAwayConstants (R := R) ()))) = _
  rw [h]
  exact Spec.map_id (.of R)

instance polynomialProjectiveUnitSection_isClosedImmersion :
    IsClosedImmersion (polynomialProjectiveUnitSection R) := by
  letI : IsClosedImmersion (polynomialProjectiveUnitSection R ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec Unit R) := by
    rw [polynomialProjectiveUnitSection_structure]
    infer_instance
  exact IsClosedImmersion.of_comp (polynomialProjectiveUnitSection R)
    (FiniteCoordinate.polynomialProjectiveSpaceToSpec Unit R)

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveUnitSection_structure
#print axioms VasiuICM.polynomialProjectiveUnitSection_isClosedImmersion

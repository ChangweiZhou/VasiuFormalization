import RequestProject.Vasiu.OriginalLevelThreeCoefficientJacobianUnit
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.RingHom.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual smoothness of the original level-three coefficient algebra over
its ground ring, from its literal equation and inverted denominator. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (R : Type) [CommRing R]

private def coefficientNaiveIdeal : Ideal (PolynomialRing R) :=
  Ideal.span (Set.range (fun _ : Unit => levelRelation R))

private def coefficientQuotientEquiv :
    (PolynomialRing R ⧸ coefficientNaiveIdeal R) ≃ₐ[R] AffineRing R :=
  Ideal.quotientEquivAlgOfEq R (by simp [coefficientNaiveIdeal,levelIdeal])

private def coefficientNaivePresentation :
    Algebra.PreSubmersivePresentation R
      (PolynomialRing R ⧸ coefficientNaiveIdeal R) (Fin 2) Unit :=
  .naive (v := fun _ : Unit => levelRelation R) (fun _ => 0)
    (fun _ _ _ => Subsingleton.elim _ _)

private def coefficientPrePresentation :
    Algebra.PreSubmersivePresentation R (AffineRing R) (Fin 2) Unit :=
  (coefficientNaivePresentation R).ofAlgEquiv (coefficientQuotientEquiv R)

private theorem coefficient_relation_pderiv :
    MvPolynomial.pderiv (0 : Fin 2) (levelRelation R) =
      -3 * cPolynomial R * (2 * bPolynomial R + cPolynomial R) := by
  simp [levelRelation,bPolynomial,cPolynomial]
  ring

private theorem coefficientPrePresentation_jacobian :
    (coefficientPrePresentation R).jacobian = coefficientJacobianBase R := by
  rw [coefficientPrePresentation,Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Matrix.det_unique,Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change coefficientQuotientEquiv R
    (Ideal.Quotient.mk (coefficientNaiveIdeal R)
      (MvPolynomial.pderiv (0 : Fin 2) (levelRelation R))) = _
  rw [coefficient_relation_pderiv]
  simp only [coefficientQuotientEquiv,Ideal.quotientEquivAlgOfEq_mk,
    coefficientJacobianBase,bBase,cBase,map_mul,map_add,map_neg,map_ofNat]

theorem originalCoordinateRing_smooth (h3 : IsUnit (3 : R)) :
    Algebra.Smooth R (CoordinateRing R) := by
  let P := coefficientPrePresentation R
  let Q : Algebra.SubmersivePresentation R (CoordinateRing R) _ _ :=
    { toPreSubmersivePresentation :=
        .comp (.localizationAway (CoordinateRing R) (denominatorBase R)) P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian,Algebra.smul_def]
        change IsUnit (algebraMap (AffineRing R) (CoordinateRing R)
          (coefficientPrePresentation R).jacobian *
          algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R))
        rw [coefficientPrePresentation_jacobian]
        exact (coefficientJacobian_isUnit R h3).mul (denominator_isUnit R) }
  letI : Algebra.IsStandardSmooth R (CoordinateRing R) := Q.isStandardSmooth
  exact Algebra.instSmoothOfIsStandardSmooth

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoordinateRing_smooth

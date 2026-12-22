import RequestProject.Vasiu.PrincipalCoverModelCoefficientDescent
import RequestProject.Vasiu.OriginalPrincipalOverlapUnitIdeal

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The chosen original common-principal overlap cover produces actual
finite-stage denominators and a unit-ideal certificate through its model iso. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {C : Type v} {R : Type u} {B0 : Type w}
  [CommRing C] [CommRing R] [Algebra C R] [CommRing B0] [Algebra C B0]
  (A : AbelianSchemeCore (Spec (.of R)))

theorem principalOverlap_model_cover_descends
    (U V : A.carrier.affineOpens) (q : AffinePrincipalOverlapData U V)
    (e : R ⊗[C] B0 ≃+* Γ(A.carrier,U.1 ⊓ V.1))
    (A0 : Subalgebra C R) (hA0 : A0.FG) :
    ∃ D : Subalgebra C R, A0 ≤ D ∧ D.FG ∧
      ∃ fD : q.points → D ⊗[C] B0,
        (∀ i, e (tensorCoefficientMap D (fD i)) = q.overlapCoefficient i) ∧
        Ideal.span (Set.range fD) = ⊤ := by
  classical
  exact principal_cover_model_coefficients_descend A0 hA0 e q.overlapCoefficient
    (q.overlapCoefficient_span_eq_top (A.identityDivisor_affine_intersection U V))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.principalOverlap_model_cover_descends

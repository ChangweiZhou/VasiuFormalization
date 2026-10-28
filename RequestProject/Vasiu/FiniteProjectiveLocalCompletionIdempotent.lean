import RequestProject.Vasiu.FiniteProjectiveIdempotentTransfer
import RequestProject.Vasiu.LocalCompletionPointFamilyRestriction

/-! Actual local-completion idempotent lift for an arbitrary nonempty finite
coordinate projective closed immersion, with original restriction readback. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem finiteIndexProjectiveLocalCompletedBase_exists_idempotent
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {κ : Type} [Fintype κ] [Nonempty κ] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B))
    (c : X ⟶ Proj (MvPolynomial.homogeneousSubmodule κ B)) [IsClosedImmersion c]
    (hc : c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ B = p)
    (d : Γ(idealPowerFamily (IsLocalRing.maximalIdeal B) p 0,⊤))
    (hd : IsIdempotentElem d) :
    ∃ s : Γ(localCompletionPointFamily B p,⊤), IsIdempotentElem s ∧
      (localCompletionPointFamilyPowerZeroRestriction B p).appTop.hom s = d := by
  obtain ⟨s,hs,hunique⟩ := finiteIndexProjectiveCompletedBase_existsUnique_idempotent
    p c hc (IsLocalRing.maximalIdeal B) d hd
  refine ⟨(localCompletionPointFamilyToCompleted B p).appTop.hom s,
    hs.1.map _, ?_⟩
  exact (localCompletionPointFamilyPowerZeroRestriction_section B p s).trans hs.2

end VasiuICM
#print axioms VasiuICM.finiteIndexProjectiveLocalCompletedBase_exists_idempotent

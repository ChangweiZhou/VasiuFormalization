import RequestProject.Vasiu.SchemeIdempotentSurjectiveClopenEffectivity
import RequestProject.Vasiu.EmbeddingSameRangeClopenEffectivity
import RequestProject.Vasiu.LocalCompletionPointFamilyFibreRange
import RequestProject.Vasiu.FiniteProjectiveLocalCompletionIdempotent
import RequestProject.Vasiu.ProperSurjectiveClosedFibreClopenEffectivity

/-! Native closed-fibre clopen effectivity for the actual localized completion
of an arbitrary nonempty finite-coordinate projective closed immersion. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem localCompletionPointFamily_clopenEffectivity_of_idempotent_lift
    {B : Type u} [CommRing B] [IsLocalRing B] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B))
    (hlift : ∀ d : Γ(idealPowerFamily (IsLocalRing.maximalIdeal B) p 0,⊤),
      IsIdempotentElem d →
      ∃ s : Γ(localCompletionPointFamily B p,⊤), IsIdempotentElem s ∧
        (localCompletionPointFamilyPowerZeroRestriction B p).appTop.hom s = d) :
    HasClosedFibreClopenEffectivity
      (pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))) := by
  let q := pullback.snd p (localCompletionPointSpecMap B ≫
    coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))
  let j := localCompletionPointFamilyPowerZeroRestriction B p
  change HasClosedFibreClopenEffectivity q
  exact clopenEffectivity_of_embeddings_sameRange j
    (q.fiberι (IsLocalRing.closedPoint (LocalCompletionPointRing B)))
    j.isEmbedding (q.fiberι _).isEmbedding
    (localCompletionPointFamilyPowerZeroRestriction_fibre_range B p)
    (scheme_clopenEffectivity_of_idempotent_lift j hlift)

theorem finiteIndexProjectiveLocalCompletedBase_closedFibre_clopen_effectivity
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {κ : Type} [Fintype κ] [Nonempty κ] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B))
    (c : X ⟶ Proj (MvPolynomial.homogeneousSubmodule κ B)) [IsClosedImmersion c]
    (hc : c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ B = p) :
    HasClosedFibreClopenEffectivity
      (pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))) :=
  localCompletionPointFamily_clopenEffectivity_of_idempotent_lift p
    (finiteIndexProjectiveLocalCompletedBase_exists_idempotent p c hc)

end VasiuICM
#print axioms VasiuICM.localCompletionPointFamily_clopenEffectivity_of_idempotent_lift
#print axioms VasiuICM.finiteIndexProjectiveLocalCompletedBase_closedFibre_clopen_effectivity

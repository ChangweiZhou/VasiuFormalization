import RequestProject.Vasiu.ProperLocalCompletionPreconnected
import RequestProject.Vasiu.LocalCompletionOriginalClosedFibreHomeomorph

/-! Actual original closed-fibre preconnectedness, using produced proper
clopen effectivity on the local completion and the actual fibre homeomorphism.
A preconnected fibre of that local-completion family is still an explicit
premise; neither geometric connectedness nor nonemptiness is inferred. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem proper_original_closedFibre_preconnected_of_localCompletion_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of (LocalCompletionPointRing B)))
    (hs : PreconnectedSpace ((pullback.snd p
      (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))).fiber s)) :
    PreconnectedSpace (p.fiber (IsLocalRing.closedPoint B)) :=
  original_closedFibre_preconnected_of_localCompletion B p
    (properLocalCompletionPoint_closedFibre_preconnected p s hs)

end VasiuICM
#print axioms VasiuICM.proper_original_closedFibre_preconnected_of_localCompletion_fibre

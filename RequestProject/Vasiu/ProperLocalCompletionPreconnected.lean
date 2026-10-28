import RequestProject.Vasiu.ProperLocalCompletionClopenEffectivity
import RequestProject.Vasiu.LocalClopenEffectivityPreconnectedFibre

/-! Produced effectivity, rather than an extra lifting hypothesis, supplies
closed-fibre preconnectedness from one actual fibre of the local-completion
base change of a proper flat finitely presented original family. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem properLocalCompletionPoint_closedFibre_preconnected
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of (LocalCompletionPointRing B)))
    (hs : PreconnectedSpace ((pullback.snd p
      (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))).fiber s)) :
    PreconnectedSpace ((pullback.snd p
      (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))).fiber
          (IsLocalRing.closedPoint (LocalCompletionPointRing B))) := by
  exact local_flat_lfp_closedFibre_preconnected_of_effectivity
    (pullback.snd p (localCompletionPointSpecMap B ≫
      coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)))
    (properLocalCompletionPoint_closedFibre_clopen_effectivity p) s hs
end VasiuICM
#print axioms VasiuICM.properLocalCompletionPoint_closedFibre_preconnected

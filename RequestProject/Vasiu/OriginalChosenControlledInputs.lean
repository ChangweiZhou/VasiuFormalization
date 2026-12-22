import RequestProject.Vasiu.OriginalSaturatedCanonicalPairCompatibility
import RequestProject.Vasiu.ActualLocalizedAbelianModel
import RequestProject.Vasiu.ActualFinitePairWitnessStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Produce actual local models, pair witnesses and one common original stage
from the original abelian scheme and the genuinely chosen saturated cover.
This does not identify a glued model with the original scheme. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

set_option genInjectivity false in
structure OriginalChosenControlledInputs
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (A : AbelianSchemeCore O) where
  models : ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index,
    ActualLocalizedAbelianModel R i ((chosenOriginalSaturatedPrincipalCover R i O).element a)
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a))
  witnesses : ActualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index (chosenOriginalSaturatedPrincipalCover R i O).element A
    (chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap (chosenOriginalSaturatedPrincipalCover R i O).originalPairMap
    (chosenOriginalSaturatedPrincipalCover R i O).originalPair_left (chosenOriginalSaturatedPrincipalCover R i O).originalPair_right models
  commonStage : witnesses.CommonStage

theorem nonempty_originalChosenControlledInputs
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (A : AbelianSchemeCore O) :
    Nonempty (OriginalChosenControlledInputs R i O A) := by
  classical
  let M : ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index,
      ActualLocalizedAbelianModel R i ((chosenOriginalSaturatedPrincipalCover R i O).element a)
        (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)) :=
    fun a => Classical.choice (nonempty_actualLocalizedAbelianModel R i
      ((chosenOriginalSaturatedPrincipalCover R i O).element a) (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)))
  let W : ActualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index (chosenOriginalSaturatedPrincipalCover R i O).element A
      (chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap (chosenOriginalSaturatedPrincipalCover R i O).originalPairMap
      (chosenOriginalSaturatedPrincipalCover R i O).originalPair_left (chosenOriginalSaturatedPrincipalCover R i O).originalPair_right M :=
    Classical.choice (nonempty_actualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index
      (chosenOriginalSaturatedPrincipalCover R i O).element A (chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap (chosenOriginalSaturatedPrincipalCover R i O).originalPairMap
      (chosenOriginalSaturatedPrincipalCover R i O).originalPair_left (chosenOriginalSaturatedPrincipalCover R i O).originalPair_right M)
  exact ⟨⟨M, W, Classical.choice W.nonempty_commonStage⟩⟩

/-- A choice of actual input data with no model, witness, cover or range premise. -/
def chosenOriginalControlledInputs
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (A : AbelianSchemeCore O) : OriginalChosenControlledInputs R i O A :=
  Classical.choice (nonempty_originalChosenControlledInputs R i O A)

end VasiuICM.ActualStageAtlas

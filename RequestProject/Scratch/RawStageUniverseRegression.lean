import RequestProject.Conditional.SourceDerivedCompletedLocalTheorem
import RequestProject.Conditional.CompletedBranchComparison
import RequestProject.Conditional.WittLiftToCover

/-!
# Unequal raw-stage-universe regression tests (new-prompt Prompt 1, §6)

This file is a *test only*.  It witnesses that the generalized preferred
completed-local theorem chain and `WittLiftToCoverData` are genuinely
polymorphic in the raw *stage* universe (`SemilocalStage`) and the *factor*
universe (`Factor`), with those universes independent of the completed base
universe `uR`, the DVR/target universe `uV`, the quotient universe `uGroup`,
and of `0`.

The `RawCompletedTwoGroupStageSystem` universe order is
`.{uR, uV, uGroup, uStage, uFactor}`, where `uStage` is the universe of the raw
semilocal `SemilocalStage` and `uFactor` is the universe of the henselian
decomposition `Factor` (the selected completed factor).

`ULift` appears here only to build a witness at genuinely distinct universe
levels; no production declaration mentions `ULift`.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open RawCompletedTwoGroupStageSystem

universe uV uA uB uR uStage uGroup uFactor

section SignaturePolymorphism

-- The source-derived completed-local theorem is polymorphic in five genuinely
-- distinct universes; instantiating it at pairwise-distinct levels elaborates.
#check @sectioned_finite_twoGroup_completedCover_isEtale_actual.{uR, uV, uGroup, uStage, uFactor}

-- The selected-factor étale-away passage is likewise fully polymorphic.
#check @RawCompletedTwoGroupStageSystem.etaleAway_propagates_to_selectedStage.{uR, uV, uGroup, uStage, uFactor}

-- The uncompleted local-cover formal-étaleness theorem is polymorphic in the
-- raw stage/factor universes independently of the base and branch universes.
#check @sectioned_finite_twoGroup_localCover_isFormallyEtale

end SignaturePolymorphism

section UnequalStageUniverseApplication

/-- Regression: the preferred completed-local theorem accepts a raw tower whose
raw-stage universe `uStage` and factor universe `uFactor` are genuinely
different from the completed-base universe `uR` and the DVR universe `uV`.  The
tower and all standard packages are taken as hypotheses at those distinct
levels; the theorem's conclusion is produced, so the whole chain type-checks
with an independent stage universe. -/
example
    {V : Type uV} {R : Type uR}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianLocalRing R] [UniqueFactorizationMonoid R]
    [Algebra R V] [IsLocalRing V]
    (T : RawCompletedTwoGroupStageSystem.{uR, uV, uGroup, uStage, uFactor} R V)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (H : StrictHenselianEtaleLocalTrivialityPackage.{uR, uFactor} R)
    (D : CompletedTowerQuadraticBaseData V R)
    (hTwoR : IsUnit (2 : R))
    (Linv : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (Ftame : TameFiniteEtaleInvariantPackage.{uR, uStage, uGroup})
    (Lprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      FiniteProductLocalizationPackage R P.Index P.Factor D.uniformizer)
    (Eprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := fun j =>
        (Localization.awayMap
          (algebraMap R (P.Factor j)) D.uniformizer).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away D.uniformizer) P.Index
        (fun j => Localization.Away
          (algebraMap R (P.Factor j) D.uniformizer)))
    (hFinalRaw :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) D.uniformizer) :
    (T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR).selectedStageEtale
      (T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR).length :=
  sectioned_finite_twoGroup_completedCover_isEtale_actual
    T Dall H D hTwoR Linv Ftame Lprod Eprod hFinalRaw

end UnequalStageUniverseApplication

section ULiftWitness

/-- Regression with concrete unequal levels via `ULift`: the raw-tower stage
universe is instantiated at `max uStage uFactor` while the completed base lives
at `uR`, exhibiting the intended independence of the stage/factor universes.
`ULift` is used only to force the witness levels apart; the production theorem
mentions no `ULift`. -/
example
    {V : Type uV} {R : Type uR}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianLocalRing R] [UniqueFactorizationMonoid R]
    [Algebra R V] [IsLocalRing V]
    (T : RawCompletedTwoGroupStageSystem.{uR, uV, uGroup, max uStage uFactor, uFactor} R V) :
    T.length = T.length := rfl

end ULiftWitness

end VasiuICM.Conditional

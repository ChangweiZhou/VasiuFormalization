import RequestProject.Conditional.SourceDerivedCompletedLocalTheorem
import RequestProject.Verified.LocalizedTameInvariantUnconditional

/-!
# The source-derived completed local theorem without the localization/invariants input

`RequestProject/Verified/LocalizedTameInvariantUnconditional.lean` proves the package
`VasiuICM.Conditional.LocalizationTameInvariantPackage`.  This file records the payoff for
the headline completed-local statement of §7 of `Vasiu_integral_models_streamlined.tex`
(the completed local `(2)`-group argument behind Proposition `prop:downward-descent`):
`VasiuICM.Conditional.sectioned_finite_twoGroup_completedCover_isEtale_actual` no longer
takes the localization/invariants package as an argument.

Every other hypothesis of that theorem is unchanged.
-/

namespace VasiuICM
namespace Verified

open VasiuICM.Conditional
open VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

noncomputable section

universe u v uGroup uStage uFactor

/-- **Source-derived completed local theorem with the localization/invariants package
discharged.**

`VasiuICM.Conditional.sectioned_finite_twoGroup_completedCover_isEtale_actual` without its
`Linv` argument: localization of invariants is now a theorem
(`VasiuICM.Verified.localizationTameInvariantPackage`).  All remaining hypotheses — the
strict-henselian étale local triviality package, the tame finite étale invariant package,
the finite-product localization and étale-factor packages, and the final raw stage
input — are exactly as before. -/
theorem sectioned_finite_twoGroup_completedCover_isEtale_unconditional
    {V : Type v} {R : Type u}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [IsLocalRing R]
    [HenselianLocalRing R] [UniqueFactorizationMonoid R]
    [Algebra R V] [IsLocalRing V]
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (H : StrictHenselianEtaleLocalTrivialityPackage.{u, uFactor} R)
    (D : CompletedTowerQuadraticBaseData V R)
    (hTwoR : IsUnit (2 : R))
    (Ftame : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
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
    let S := T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR
    S.selectedStageEtale S.length :=
  sectioned_finite_twoGroup_completedCover_isEtale_actual T Dall H D hTwoR
    localizationTameInvariantPackage Ftame Lprod Eprod hFinalRaw

end

end Verified
end VasiuICM

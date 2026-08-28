import RequestProject.Conditional.ActualEtaleAwayPropagation
import RequestProject.Conditional.BottomBaseTransport
import RequestProject.Conditional.SourceDerivedHorizontalLocalization

/-!
# Source-derived completed local two-group theorem

This module closes the preferred completed local theorem from the original
source.  All stagewise conclusions are derived from the corrected raw tower;
only the narrow standard decomposition, invariant, and strict-henselian inputs
remain parameters.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open RawCompletedTwoGroupStageSystem

noncomputable section

universe u v uGroup uStage uFactor

/-- **Source-derived completed local theorem (original source, completed local
`(2)`-group argument).**  The final selected completed cover is étale.  Relative
adjacent alternatives, faithfulness, étaleness off the uniformizer, the first
bad stage, horizontal parity, and the quadratic contradiction are all derived
inside the proof. -/
theorem sectioned_finite_twoGroup_completedCover_isEtale_actual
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
    (Linv : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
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
    S.selectedStageEtale S.length := by
  let S := T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR
  change S.selectedStageEtale S.length
  have hRelFaith : ∀ i, i < S.length →
      letI := S.stageCommRing i
      letI := S.stageAlgebra i
      letI := S.stageCommRing (i + 1)
      letI := S.stageAlgebra (i + 1)
      letI : Algebra (S.SelectedCompletedStage i)
          (S.SelectedCompletedStage (i + 1)) := (S.completedStageMap i).toAlgebra
      FaithfulSMul (S.SelectedCompletedStage i)
        (S.SelectedCompletedStage (i + 1)) := by
    intro i hi
    exact T.relativeNextSelected_faithful i (Dall i hi) hi hTwoR
  have hAlt : ∀ i, (hi : i < S.length) →
      letI := S.stageCommRing i
      letI := S.stageAlgebra i
      letI := S.stageDomain i
      letI := S.stageCommRing (i + 1)
      letI := S.stageAlgebra (i + 1)
      letI := S.stageDomain (i + 1)
      letI : Algebra (S.SelectedCompletedStage i)
          (S.SelectedCompletedStage (i + 1)) := (S.completedStageMap i).toAlgebra
      letI : FaithfulSMul (S.SelectedCompletedStage i)
          (S.SelectedCompletedStage (i + 1)) := hRelFaith i hi
      SelectedAdjacentAlternative (S.SelectedCompletedStage i)
        (S.SelectedCompletedStage (i + 1)) := by
    intro i hi
    exact T.all_relativeAdjacentAlternatives i (Dall i hi) Dall hTwoR i hi
  have hAwayAll : ∀ i, i ≤ S.length →
      letI := S.stageCommRing i
      letI := S.stageAlgebra i
      EtaleAwayFromUniformizer R (S.CompletedStage i) D.uniformizer :=
    T.etaleAway_propagates_to_constructedSelectedTower Dall D.uniformizer hTwoR
      Linv Ftame Lprod Eprod hFinalRaw
  by_contra hFinalBad
  obtain ⟨i, hi, hPrev, hBad, ePrev, Q⟩ :=
    exists_firstBadStage_with_bottomQuadraticGenericFiber
      S H hRelFaith hAlt hFinalBad
  letI := S.stageCommRing (i + 1)
  letI := S.stageAlgebra (i + 1)
  letI := S.stageDomain (i + 1)
  letI := S.stageNormal (i + 1)
  letI := S.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
  letI : Module.Finite R (S.CompletedStage (i + 1)) := S.stageFinite (i + 1)
  obtain ⟨Q⟩ := Q
  have hAway := hAwayAll (i + 1) (Nat.succ_le_of_lt hi)
  let Lhorizontal := unramifiedEssFiniteTypeAwayToPrimeLocalizationPackage
    R (S.CompletedStage (i + 1))
  have hEven : HorizontalEvenMultiplicity
      Q.integralRepresentative D.uniformizer :=
    horizontalEven_of_etaleAwayUniformizer_sourceDerived
      Lhorizontal Q D.uniformizer D.uniformizer_prime hAway
  let AD := actualSectionedQuadraticData_of_stage
    S D (i + 1) (Nat.succ_le_of_lt hi) Q hEven
  have hEtale : Algebra.Etale R (S.CompletedStage (i + 1)) :=
    sectioned_quadratic_normalization_isEtale AD hTwoR
  exact hBad hEtale

end

end VasiuICM.Conditional

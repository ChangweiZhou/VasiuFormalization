import RequestProject.Conditional.LocalizedTameInvariant
import RequestProject.Conditional.LocalizedProductFactor
import RequestProject.Conditional.RelativeSelectedEquivalence

/-!
# Actual étaleness-away propagation through the raw completed tower

This module formalizes the reverse propagation and selected-factor passage in
the completed local `(2)`-group argument of the original source.
-/

namespace VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

noncomputable section

universe u v uGroup uStage uFactor

variable {R : Type u} {V : Type v}
  [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-- **Reverse raw-stage propagation in the source completed local tower.**
Starting from the source's final raw stage, étaleness away from `π` descends
through every actual adjacent order-two invariant stage. -/
theorem etaleAway_propagates_to_rawStage
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (π : R) (hTwoR : IsUnit (2 : R))
    (L : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (F : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (hFinal :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) π) :
    ∀ i, i ≤ T.length →
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      EtaleAwayFromUniformizer R (T.SemilocalStage i) π := by
  intro i hi
  refine Nat.decreasingInduction (motive := fun k _ =>
    letI := T.stageCommRing k
    letI := T.stageAlgebra k
    EtaleAwayFromUniformizer R (T.SemilocalStage k) π) ?_ hFinal hi
  intro k hk hUpper
  exact T.etaleAway_descends_one_adjacentStage k hk π hTwoR L F hUpper

/-- **Bottom endpoint test for source reverse propagation.**  The source's raw
stage zero is étale away from `π` whenever its top raw stage is. -/
theorem etaleAway_rawStage_zero
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (π : R) (hTwoR : IsUnit (2 : R))
    (L : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (F : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (hFinal :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) π) :
    letI := T.stageCommRing 0
    letI := T.stageAlgebra 0
    EtaleAwayFromUniformizer R (T.SemilocalStage 0) π := by
  exact T.etaleAway_propagates_to_rawStage π hTwoR L F hFinal 0 (Nat.zero_le _)

/-- **Predecessor endpoint test for source reverse propagation.**  For a
nonempty tower this obtains the penultimate stage through the general reverse
propagation theorem. -/
theorem etaleAway_rawStage_predecessor
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (π : R) (hTwoR : IsUnit (2 : R))
    (L : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (F : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (hpos : 0 < T.length)
    (hFinal :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) π) :
    letI := T.stageCommRing (T.length - 1)
    letI := T.stageAlgebra (T.length - 1)
    EtaleAwayFromUniformizer R (T.SemilocalStage (T.length - 1)) π := by
  apply T.etaleAway_propagates_to_rawStage π hTwoR L F hFinal
  omega

/-- **Passage to every actual selected factor in the source tower.**  Reverse
raw-stage propagation is followed by the genuine localized finite-product
decomposition and its selected projection factor. -/
theorem etaleAway_propagates_to_selectedStage
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (π : R) (hTwoR : IsUnit (2 : R))
    (L : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (F : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (Lprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      FiniteProductLocalizationPackage R P.Index P.Factor π)
    (Eprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away π) P.Index
        (fun j => Localization.Away (algebraMap R (P.Factor j) π)))
    (hFinal :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) π) :
    ∀ i, i ≤ T.length →
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      let j := selectedFactorIndex (P := P) (T.stageSection i)
      letI := P.factor_commRing j
      letI := P.factor_algebra j
      EtaleAwayFromUniformizer R (T.SelectedCompletedStage i) π := by
  intro i hi
  have hRaw := T.etaleAway_propagates_to_rawStage π hTwoR L F hFinal i hi
  let eLoc := VasiuICM.Conditional.localizedStageDecomposition T i π (Lprod i)
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.indexFintype
  letI := fun k => P.factor_commRing k
  letI := fun k => P.factor_algebra k
  change EtaleAwayFromUniformizer R (P.Factor j) π
  exact etaleAway_selectedFactor_of_decomposition P (T.stageSection i) π
    eLoc (Eprod i) hRaw

/-- **Length formula for the source's constructed selected tower.** -/
@[simp] theorem selectedTower_length
    (T : RawCompletedTwoGroupStageSystem R V)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (hTwoR : IsUnit (2 : R)) :
    (T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR).length =
      T.length := rfl

/-- **Stage formula for the source's constructed selected tower.** -/
@[simp] theorem selectedTower_stage
    (T : RawCompletedTwoGroupStageSystem R V)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (hTwoR : IsUnit (2 : R)) (i : ℕ) :
    (T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR).CompletedStage i =
      T.SelectedCompletedStage i := rfl

/-- **Compatibility with the selected tower constructed in the source
argument.**  Every stage of that derived tower is étale away from `π`; this is
a theorem, not a field of a propagation package. -/
theorem etaleAway_propagates_to_constructedSelectedTower
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (π : R) (hTwoR : IsUnit (2 : R))
    (L : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (F : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (Lprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      FiniteProductLocalizationPackage R P.Index P.Factor π)
    (Eprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let P := T.stageDecomposition i
      letI := P.indexFintype
      letI := fun j => P.factor_commRing j
      letI := fun j => P.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap R (P.Factor j)) π).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away π) P.Index
        (fun j => Localization.Away (algebraMap R (P.Factor j) π)))
    (hFinal :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) π) :
    let S := T.completedSelectedStageTowerData_of_twoGroupRawSystem Dall hTwoR
    ∀ i, i ≤ S.length →
      letI := S.stageCommRing i
      letI := S.stageAlgebra i
      EtaleAwayFromUniformizer R (S.CompletedStage i) π := by
  intro S
  intro i hi
  rw [selectedTower_length] at hi
  convert etaleAway_propagates_to_selectedStage T π hTwoR L F Lprod Eprod hFinal i hi using 2
  -- Mathlib v4.31: `convert` leaves the definitional comparison of the stages.
  all_goals first
    | rfl
    | exact Iff.rfl
    | with_unfolding_all exact Iff.rfl

end

end VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

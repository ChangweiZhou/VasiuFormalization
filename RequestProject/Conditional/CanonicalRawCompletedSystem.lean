import RequestProject.Conditional.RelativeAdjacentBridge
import RequestProject.Conditional.CanonicalStageDecomposition
import RequestProject.Conditional.CanonicalStageZeroInstances
import RequestProject.Conditional.CanonicalCompletedStageSections
import RequestProject.Conditional.CanonicalCompletedAdjacentSecondBaseChange
import RequestProject.Conditional.CanonicalAdjacentQuotient

/-!
# The canonical raw completed two-group stage system (assembly round)

This module assembles the already-proved canonical declarations into the actual
raw-system constructor `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`.
No new mathematical infrastructure is introduced: every nontrivial field is
filled by an existing canonical declaration.

Universe order recorded from `#print`:
* `RawCompletedTwoGroupStageSystem.{u_3, u_4, u_5, u_6, u_7}` — `u_3 = R`
  (completed base), `u_4 = V` (local target), `u_5 = AdjacentQuotient`,
  `u_6 = SemilocalStage`, `u_7` = factor universe of the henselian
  decomposition.
* `HenselianFiniteAlgebraDecomposition` carries the factor universe propagated to
  `u_7`.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 4000000

/-- **The canonical raw completed two-group stage system** built from the global
two-group tower.

Assembles the previously constructed canonical stage decomposition, stage
functoriality, normal-factor packages, completed stage sections, raw completed
transition maps, the zero selected-factor equivalence, the padded adjacent
quotients, their completed action, invariant identity, injectivity, and relative
finiteness into the actual raw-system structure
`RawCompletedTwoGroupStageSystem CompletedBase V`.

Inputs:
* `Dquot` — the finite group quotient data,
* `T` — the two-group tower,
* `z`, `w` — the Witt lift point and its cover lift,
* `π`, `hπ` — a uniformizer of the DVR `V`,
* `Dbase` — the completed strictly henselian local-base data over the branch
  prime `w.basePrime π` with target `V`,
* `hRestricts` — its localized section restriction identity,
* `posData` — the narrow positive-stage decomposition data,
* `hTwoA` — invertibility of `2` in `A`.

All local-ring, henselian, domain, integrally-closed and algebra instances on the
completed base `CompletedBase` are installed internally from `Dbase`; the
stage-zero Noetherian and module-finiteness instances are installed from
`Dquot`. -/
noncomputable def RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
    {V A B G : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type*} [CommRing CompletedBase]
    (Dquot : FiniteGroupQuotientData A B G)
    (T : TwoGroupTower B G)
    (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z)
    (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R;
      letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A)) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    RawCompletedTwoGroupStageSystem CompletedBase V := by
  letI hp : (w.basePrime π).IsPrime := w.basePrime_isPrime π hπ
  letI : IsLocalRing CompletedBase := Dbase.local_R
  letI : HenselianLocalRing CompletedBase := Dbase.henselian_R
  letI : IsDomain CompletedBase := Dbase.domain_R
  letI : UniqueFactorizationMonoid CompletedBase := Dbase.ufd_R
  letI : IsIntegrallyClosed CompletedBase := inferInstance
  letI : Algebra (Localization.AtPrime (w.basePrime π)) CompletedBase :=
    Dbase.baseMap.toAlgebra
  letI : Algebra CompletedBase V := Dbase.evaluation.toAlgebra
  haveI : Module.Flat (Localization.AtPrime (w.basePrime π)) CompletedBase := by
    have h := Dbase.faithfullyFlat
    unfold RingHom.FaithfullyFlat at h
    infer_instance
  haveI : IsNoetherianRing (T.StageRing 0) := T.stageZero_isNoetherian Dquot
  haveI : Module.Finite (T.StageRing 0) B := T.stageZero_to_top_moduleFinite Dquot
  refine
    { length := T.n
      SemilocalStage := fun i => CanonicalRawCompletedStage T (w.basePrime π) CompletedBase i
      stageCommRing := fun i => inferInstance
      stageAlgebra := fun i => inferInstance
      stageDecomposition := fun i =>
        canonicalStageDecomposition T Dquot (w.basePrime π) CompletedBase posData i
      stageFunctoriality := fun i =>
        canonicalStageFunctoriality T Dquot (w.basePrime π) CompletedBase posData i
      normalFactors := fun i =>
        canonicalStageNormalFactors T Dquot (w.basePrime π) CompletedBase posData i
      stageSection := fun i =>
        canonicalCompletedStageSection z w T π hπ Dbase hRestricts i
      semilocalStageMap := fun i =>
        canonicalRawCompletedStageMap T (w.basePrime π) CompletedBase i
      sectionCompatible := fun i =>
        canonicalCompletedStageSection_compatible z w T π hπ Dbase hRestricts i
      zeroEquiv :=
        canonicalZeroSelectedFactorEquiv T Dquot (w.basePrime π) CompletedBase
          (canonicalCompletedStageSection z w T π hπ Dbase hRestricts 0)
      AdjacentQuotient := fun i => CanonicalAdjacentQuotient T i
      adjacentGroup := fun i => canonicalAdjacentGroup T i
      adjacentFintype := fun i => canonicalAdjacentFintype T i
      adjacentCardTwo := fun i hi => canonicalAdjacentCardTwo T i hi
      adjacentAction := fun i hi =>
        canonicalCompletedAdjacentAction T i hi (w.basePrime π) CompletedBase
      adjacentInvariant := fun i hi =>
        canonicalAdjacentInvariant T i hi (w.basePrime π) CompletedBase hTwoA
      adjacentMapInjective := fun i hi =>
        canonicalAdjacentMapInjective T i (w.basePrime π) CompletedBase
      adjacentFinite := fun i hi =>
        canonicalAdjacentFinite T i hi (w.basePrime π) CompletedBase }

section Formulas

variable {V A B G : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type*} [CommRing CompletedBase]
    (Dquot : FiniteGroupQuotientData A B G)
    (T : TwoGroupTower B G)
    (z : Open.WittLiftPointData V A)
    (w : CoverWittLiftPointData V A B z)
    (π : V) (hπ : Irreducible π)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R;
      letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A))

/-- **Length formula** for the canonical raw completed two-group stage system:
its length is the tower length `T.n`. -/
@[simp] theorem ofGlobalTwoGroupTower_length :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    (RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
        Dquot T z w π hπ Dbase hRestricts posData hTwoA).length = T.n := rfl

/-- **Stage-carrier formula** for the canonical raw completed two-group stage
system: the `i`-th raw semilocal stage is the canonical raw completed stage. -/
@[simp] theorem ofGlobalTwoGroupTower_stage (i : ℕ) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    letI := Dbase.baseMap.toAlgebra
    (RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
        Dquot T z w π hπ Dbase hRestricts posData hTwoA).SemilocalStage i
      = CanonicalRawCompletedStage T (w.basePrime π) CompletedBase i := rfl

/-- **Stage-map formula** for the canonical raw completed two-group stage system:
the `i`-th adjacent transition map is the canonical raw completed transition
map. -/
@[simp] theorem ofGlobalTwoGroupTower_stageMap (i : ℕ) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    letI := Dbase.baseMap.toAlgebra
    (RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
        Dquot T z w π hπ Dbase hRestricts posData hTwoA).semilocalStageMap i
      = canonicalRawCompletedStageMap T (w.basePrime π) CompletedBase i := rfl

/-- **Stage-section formula** for the canonical raw completed two-group stage
system: the `i`-th stage section is the canonical completed stage section. -/
@[simp] theorem ofGlobalTwoGroupTower_stageSection (i : ℕ) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    (RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
        Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageSection i
      = canonicalCompletedStageSection z w T π hπ Dbase hRestricts i := rfl

end Formulas

end VasiuICM.Conditional

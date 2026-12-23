import RequestProject.Conditional.WittLiftToCover
import RequestProject.Conditional.CanonicalRawCompletedSystem
import RequestProject.Conditional.CanonicalCompletedStageEndpoints

/-!
# Genuine Witt-lift to completed-cover adapter

This module defines the `WittLiftToCoverData` completed-cover package attached to
one Witt lift, the completed-to-local formal-étale consumption theorems, and the
canonical constructor `WittLiftToCoverData.ofGlobalTwoGroupTower` that builds the
package (both its raw tower and terminal comparison) from the global two-group
tower via `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` and
`canonicalTerminalRawComparison`.

Split out of `WittLiftToCover.lean` so that the canonical raw-system constructor
(which transitively depends on the `CoverWittLiftPointData` machinery in
`WittLiftToCover.lean`) can be consumed here without an import cycle.
-/

namespace VasiuICM

noncomputable section

namespace Conditional

open Verified
open RawCompletedTwoGroupStageSystem

-- Mathlib v4.31: the localization map between prime localizations is no longer an instance.
attribute [local instance] Localization.AtPrime.algebraOfLiesOver

universe uV uA uB uR uGroup uG uStage uFactor
-- Lean 4.31: the relative-data field universe is no longer inferred; name it.
universe uRel

/-- **Genuine completed-cover data attached to one Witt lift in the source.**
Every field is now primitive construction data or a narrow standard input
(Prompt 2, §3): no field stores an étaleness conclusion.  In particular the
former conclusion-shaped field `finalRawEtaleAway` has been deleted; terminal raw
étaleness is instead *derived* at theorem consumption time from the global
generic hypothesis, using the primitive `terminalRawComparison` (an equivalence
of constructed algebras) and the vertical-parameter equality
`quadraticUniformizer_eq`. -/
structure WittLiftToCoverData
    (V : Type uV) (A : Type uA) (B : Type uB)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    (π : V) (hπ : Irreducible π) (z : Open.WittLiftPointData V A)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}) where
  /-- The primitive actual lift of this Witt point to the cover. -/
  coverLift : CoverWittLiftPointData V A B z
  /-- Completed strictly henselian base ring. -/
  CompletedBase : Type uR
  /-- Ring structure on the completed base. -/
  completedBaseCommRing : CommRing CompletedBase
  /-- Standard completed local-base construction data. -/
  completedBaseData :
    letI := coverLift.chosenPrime_isPrime π hπ
    letI : ((coverLift.chosenPrime π).comap (algebraMap A B)).IsPrime :=
      Ideal.IsPrime.comap (algebraMap A B)
    GSTCompletedLocalBaseData
      (Localization.AtPrime ((coverLift.chosenPrime π).comap (algebraMap A B))) CompletedBase V
  /-- The completed evaluation restricts to the branch-base local section derived
  from the actual cover lift (Prompt 1, §4).  Both sides have domain
  `Localization.AtPrime (coverLift.basePrime π)`; no `HEq` remains in the
  preferred canonical-tower interface. -/
  completedEvaluation_restricts :
    letI := coverLift.basePrime_isPrime π hπ
    completedBaseData.localizedSection = (coverLift.baseLocalMapToDVR π hπ).toRingHom
  /-- The actual raw completed two-group tower. -/
  tower :
    letI := completedBaseCommRing
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    RawCompletedTwoGroupStageSystem.{uR, uV, uGroup, uStage, uFactor} CompletedBase V
  /-- Comparison between the original localized cover branch and the final
  selected completed factor. -/
  localBranchComparison :
    letI := coverLift.chosenPrime_isPrime π hπ
    letI := completedBaseCommRing
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    CompletedLocalCoverAdapter completedBaseData (Localization.AtPrime (coverLift.chosenPrime π)) tower
  /-- Standard data for every relative adjacent stage. -/
  relativeData :
    letI := completedBaseCommRing
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    ∀ i, i < tower.length →
      RelativeAdjacentStandardData.{uRel, uR, uV, uGroup, uStage, uFactor} tower i
  /-- Strict-henselian finite étale triviality at the completed base. -/
  strictHenselianTriviality :
    letI := completedBaseCommRing
    letI := completedBaseData.local_R
    StrictHenselianEtaleLocalTrivialityPackage.{uR, uFactor} CompletedBase
  /-- The completed base's uniformizer/quadratic infrastructure. -/
  quadraticBaseData :
    letI := completedBaseCommRing
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.evaluationAlgebra
    CompletedTowerQuadraticBaseData V CompletedBase
  /-- Residue characteristic differs from two. -/
  two_isUnit :
    letI := completedBaseCommRing
    IsUnit (2 : CompletedBase)
  /-- Standard localization tame invariant. -/
  localizationInvariant : LocalizationTameInvariantPackage.{uStage, uStage, uGroup}
  /-- Standard finite étale tame invariant. -/
  tameInvariant : TameFiniteEtaleInvariantPackage.{uR, uStage, uGroup}
  /-- Localization commutes with each finite product decomposition. -/
  productLocalization :
    letI := completedBaseCommRing
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    ∀ i,
    letI := tower.stageCommRing i
    letI := tower.stageAlgebra i
    let Pstage := tower.stageDecomposition i
    letI := Pstage.indexFintype
    letI := fun j => Pstage.factor_commRing j
    letI := fun j => Pstage.factor_algebra j
    FiniteProductLocalizationPackage CompletedBase Pstage.Index Pstage.Factor
      quadraticBaseData.uniformizer
  /-- Étaleness of a finite product yields étaleness of each localized factor. -/
  productEtaleFactor :
    letI := completedBaseCommRing
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    ∀ i,
    letI := tower.stageCommRing i
    letI := tower.stageAlgebra i
    let Pstage := tower.stageDecomposition i
    letI := Pstage.indexFintype
    letI := fun j => Pstage.factor_commRing j
    letI := fun j => Pstage.factor_algebra j
    letI := fun j =>
      (Localization.awayMap (algebraMap CompletedBase (Pstage.Factor j))
        quadraticBaseData.uniformizer).toAlgebra
    FiniteProductEtaleFactorPackage
      (Localization.Away quadraticBaseData.uniformizer) Pstage.Index
      (fun j => Localization.Away
        (algebraMap CompletedBase (Pstage.Factor j) quadraticBaseData.uniformizer))
  /-- **Terminal raw comparison datum (Prompt 2, §1).**  A primitive equivalence
  of constructed algebras identifying the completed base change of the finite raw
  local algebra `A_p ⊗_A B` with the terminal raw semilocal stage.  It stores
  **no** étaleness statement; terminal raw étaleness is derived at theorem
  consumption time from the global generic hypothesis. -/
  terminalRawComparison :
    letI := coverLift.chosenPrime_isPrime π hπ
    let p := (coverLift.chosenPrime π).comap (algebraMap A B)
    letI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
    letI := completedBaseCommRing
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    letI : Algebra (Localization.AtPrime p) CompletedBase :=
      completedBaseData.baseMap.toAlgebra
    letI := tower.stageCommRing tower.length
    letI := tower.stageAlgebra tower.length
    CompletedRawTerminalComparison
      A B (Localization.AtPrime p) CompletedBase
      (tower.SemilocalStage tower.length)
  /-- **Vertical-parameter equality (Prompt 2, §2).**  The completed base's
  quadratic uniformizer equals the image, under the completed base map, of the
  base uniformizer localized at the contracted base prime.  This transports the
  derived terminal étale-away statement (whose uniformizer is the image of `π`)
  onto the stored quadratic uniformizer. -/
  quadraticUniformizer_eq :
    letI := coverLift.chosenPrime_isPrime π hπ
    let p := (coverLift.chosenPrime π).comap (algebraMap A B)
    letI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
    letI := completedBaseCommRing
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.evaluationAlgebra
    quadraticBaseData.uniformizer =
      completedBaseData.baseMap (algebraMap V (Localization.AtPrime p) π)

/-- **Constructor from an actual cover lift and the remaining completed geometric
construction data.**  This named constructor is the structure constructor with
`coverLift` first; the branch prime, its primality, lying-over, and local section
are all derived definitions and are not constructor arguments. -/
abbrev WittLiftToCoverData.ofCoverLift := @WittLiftToCoverData.mk

/-! ### Canonical Witt adapter from the global two-group tower

Landing `WittLiftToCoverData.ofGlobalTwoGroupTower`: the canonical constructor
building the Witt adapter (both its raw `tower` and its `terminalRawComparison`)
from the global two-group tower.

Universe order (from `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`):
the produced raw system is
`RawCompletedTwoGroupStageSystem.{uR, uV, uG, max (max uR uB) uA, uR}`, i.e.
`uGroup = uG`, `uStage = max (max uR uB) uA`, `uFactor = uR`, with `uR` the
completed-base universe and `uV` the DVR/target universe. -/

/-- **Forward image of `IsUnit (2 : A)` into the completed base** (Prompt §4).
The unit `2 : A` is mapped forward through `A → A_p → CompletedBase` (the
localization algebra map followed by `Dbase.baseMap`).  Derived purely by
`IsUnit.map`; no unit is reflected backward from `CompletedBase`. -/
theorem isUnit_two_completedBase
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π)
    {CompletedBase : Type*} [CommRing CompletedBase]
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hTwoA : IsUnit (2 : A)) :
    IsUnit (2 : CompletedBase) := by
  letI := w.basePrime_isPrime π hπ
  have h : IsUnit ((Dbase.baseMap.comp
      (algebraMap A (Localization.AtPrime (w.basePrime π)))) 2) := hTwoA.map _
  simpa only [RingHom.comp_apply, map_ofNat] using! h

/-- **The canonical raw completed two-group stage system attached to one Witt
lift** (`CT`).  This is `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`
specialized to the cover-lift data; it is the single tower used by every
tower-dependent field of `WittLiftToCoverData.ofGlobalTwoGroupTower`, so the raw
system is never reconstructed field by field. -/
noncomputable abbrev canonicalWittTower
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type uR} [CommRing CompletedBase]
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
    RawCompletedTwoGroupStageSystem CompletedBase V :=
  RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
    Dquot T z w π hπ Dbase hRestricts posData hTwoA

/-- **Canonical Witt adapter from the global two-group tower** (Prompt: land
`WittLiftToCoverData.ofGlobalTwoGroupTower`).

Both the raw `tower` and the primitive `terminalRawComparison` are derived from
the global two-group tower: `tower` is the canonical raw system
`canonicalWittTower` (`= RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`),
and `terminalRawComparison` is `canonicalTerminalRawComparison` aligned with the
terminal raw stage (`tower.length = T.n`, `tower.SemilocalStage tower.length =
CanonicalRawCompletedStage T (w.basePrime π) CompletedBase T.n`, both `rfl`).  The
residue-characteristic unit `two_isUnit` is obtained by `isUnit_two_completedBase`.
Every other field is a permitted primitive geometric/standard input; no raw
system, terminal comparison, or étaleness datum is accepted as an argument. -/
noncomputable def WittLiftToCoverData.ofGlobalTwoGroupTower
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type uR} [CommRing CompletedBase]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (Dquot : FiniteGroupQuotientData A B G)
    (T : TwoGroupTower B G)
    (w : CoverWittLiftPointData V A B z)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R;
      letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A))
    (localBranchComparison :
      letI := w.basePrime_isPrime π hπ
      letI := w.chosenPrime_isPrime π hπ
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      letI : Algebra (Localization.AtPrime (w.basePrime π))
          (Localization.AtPrime (w.chosenPrime π)) :=
        Verified.locAlg A B (w.chosenPrime π)
      CompletedLocalCoverAdapter Dbase (Localization.AtPrime (w.chosenPrime π))
        (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA))
    (relativeData :
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      ∀ i, i < (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).length →
        RelativeAdjacentStandardData
          (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA) i)
    (strictHenselianTriviality :
      letI := Dbase.local_R
      StrictHenselianEtaleLocalTrivialityPackage.{uR, uR} CompletedBase)
    (quadraticBaseData :
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.evaluationAlgebra
      CompletedTowerQuadraticBaseData V CompletedBase)
    (localizationInvariant :
      LocalizationTameInvariantPackage.{max (max uR uB) uA, max (max uR uB) uA, uG})
    (tameInvariant :
      TameFiniteEtaleInvariantPackage.{uR, max (max uR uB) uA, uG})
    (productLocalization :
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      ∀ i,
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageCommRing i
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageAlgebra i
      let Pstage := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageDecomposition i
      letI := Pstage.indexFintype
      letI := fun j => Pstage.factor_commRing j
      letI := fun j => Pstage.factor_algebra j
      FiniteProductLocalizationPackage CompletedBase Pstage.Index Pstage.Factor
        quadraticBaseData.uniformizer)
    (productEtaleFactor :
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      ∀ i,
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageCommRing i
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageAlgebra i
      let Pstage := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageDecomposition i
      letI := Pstage.indexFintype
      letI := fun j => Pstage.factor_commRing j
      letI := fun j => Pstage.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap CompletedBase (Pstage.Factor j))
          quadraticBaseData.uniformizer).toAlgebra
      FiniteProductEtaleFactorPackage
        (Localization.Away quadraticBaseData.uniformizer) Pstage.Index
        (fun j => Localization.Away
          (algebraMap CompletedBase (Pstage.Factor j) quadraticBaseData.uniformizer)))
    (quadraticUniformizer_eq :
      letI := w.chosenPrime_isPrime π hπ
      let p := (w.chosenPrime π).comap (algebraMap A B)
      letI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.evaluationAlgebra
      quadraticBaseData.uniformizer =
        Dbase.baseMap (algebraMap V (Localization.AtPrime p) π)) :
    WittLiftToCoverData V A B π hπ z Pdesc := by
  letI := w.basePrime_isPrime π hπ
  letI := w.chosenPrime_isPrime π hπ
  letI : IsLocalRing CompletedBase := Dbase.local_R
  letI : HenselianLocalRing CompletedBase := Dbase.henselian_R
  letI : IsDomain CompletedBase := Dbase.domain_R
  letI : UniqueFactorizationMonoid CompletedBase := Dbase.ufd_R
  letI : IsIntegrallyClosed CompletedBase := inferInstance
  letI : Algebra (Localization.AtPrime (w.basePrime π)) CompletedBase :=
    Dbase.baseMap.toAlgebra
  letI : Algebra CompletedBase V := Dbase.evaluation.toAlgebra
  letI : Algebra (Localization.AtPrime (w.basePrime π))
      (Localization.AtPrime (w.chosenPrime π)) :=
    Verified.locAlg A B (w.chosenPrime π)
  let CT := canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA
  refine
    { coverLift := w
      CompletedBase := CompletedBase
      completedBaseCommRing := inferInstance
      completedBaseData := Dbase
      completedEvaluation_restricts := hRestricts
      tower := CT
      localBranchComparison := localBranchComparison
      relativeData := relativeData
      strictHenselianTriviality := strictHenselianTriviality
      quadraticBaseData := quadraticBaseData
      two_isUnit := ?_
      localizationInvariant := localizationInvariant
      tameInvariant := tameInvariant
      productLocalization := productLocalization
      productEtaleFactor := productEtaleFactor
      terminalRawComparison := ?_
      quadraticUniformizer_eq := quadraticUniformizer_eq }
  · exact isUnit_two_completedBase w π hπ Dbase hTwoA
  · exact canonicalTerminalRawComparison T (w.basePrime π) CompletedBase

/-- **Cover-lift formula** for the canonical Witt adapter: its `coverLift` is the
input cover lift `w`. -/
@[simp] theorem ofGlobalTwoGroupTower_coverLift
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type uR} [CommRing CompletedBase]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (Dquot : FiniteGroupQuotientData A B G) (T : TwoGroupTower B G)
    (w : CoverWittLiftPointData V A B z)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R; letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A)) (lbc) (rd) (sht) (qbd) (li) (ti) (pl) (pef) (que) :
    (WittLiftToCoverData.ofGlobalTwoGroupTower (Pdesc := Pdesc)
      Dquot T w Dbase hRestricts posData hTwoA lbc rd sht qbd li ti pl pef que).coverLift = w :=
  rfl

/-- **Tower formula** for the canonical Witt adapter: its raw `tower` is the
canonical raw system `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`. -/
@[simp] theorem ofGlobalTwoGroupTower_tower
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type uR} [CommRing CompletedBase]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (Dquot : FiniteGroupQuotientData A B G) (T : TwoGroupTower B G)
    (w : CoverWittLiftPointData V A B z)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R; letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A)) (lbc) (rd) (sht) (qbd) (li) (ti) (pl) (pef) (que) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    (WittLiftToCoverData.ofGlobalTwoGroupTower (Pdesc := Pdesc)
      Dquot T w Dbase hRestricts posData hTwoA lbc rd sht qbd li ti pl pef que).tower =
      RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower
        Dquot T z w π hπ Dbase hRestricts posData hTwoA :=
  rfl

/-- **Terminal-raw-comparison formula** for the canonical Witt adapter: its
`terminalRawComparison` is `canonicalTerminalRawComparison`. -/
theorem ofGlobalTwoGroupTower_terminalRawComparison
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {CompletedBase : Type uR} [CommRing CompletedBase]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (Dquot : FiniteGroupQuotientData A B G) (T : TwoGroupTower B G)
    (w : CoverWittLiftPointData V A B z)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R; letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A)) (lbc) (rd) (sht) (qbd) (li) (ti) (pl) (pef) (que) :
    letI := w.basePrime_isPrime π hπ
    letI := Dbase.local_R
    letI := Dbase.henselian_R
    letI := Dbase.evaluation.toAlgebra
    letI : Algebra (Localization.AtPrime (w.basePrime π)) CompletedBase :=
      Dbase.baseMap.toAlgebra
    (WittLiftToCoverData.ofGlobalTwoGroupTower (Pdesc := Pdesc)
      Dquot T w Dbase hRestricts posData hTwoA lbc rd sht qbd li ti pl pef que).terminalRawComparison =
      canonicalTerminalRawComparison T (w.basePrime π) CompletedBase :=
  rfl

/-- **The chosen local branch at a Witt lift is formally étale.**  This directly
consumes the corrected completed-to-local formal-étale theorem. -/
theorem formallyEtaleLocalRing_of_wittLiftToCover
    {V : Type uV} {A : Type uA} {B : Type uB}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Module.Finite A B] [Algebra.FinitePresentation A B]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (W : WittLiftToCoverData V A B π hπ z Pdesc)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π) :
    letI := W.coverLift.chosenPrime_isPrime π hπ
    letI := Verified.locAlg A B (W.coverLift.chosenPrime π)
    Algebra.FormallyEtale
      (Localization.AtPrime ((W.coverLift.chosenPrime π).comap (algebraMap A B)))
      (Localization.AtPrime (W.coverLift.chosenPrime π)) := by
  letI := W.coverLift.chosenPrime_isPrime π hπ
  letI := W.completedBaseCommRing
  letI := W.completedBaseData.local_R
  letI := W.completedBaseData.henselian_R
  letI := W.completedBaseData.domain_R
  letI := W.completedBaseData.ufd_R
  letI := W.completedBaseData.evaluationAlgebra
  -- Derive terminal raw étale-away from the global generic hypothesis (Prompt 2).
  letI hpprime : ((W.coverLift.chosenPrime π).comap (algebraMap A B)).IsPrime :=
    Ideal.IsPrime.comap (algebraMap A B)
  letI : Algebra
      (Localization.AtPrime ((W.coverLift.chosenPrime π).comap (algebraMap A B)))
      W.CompletedBase := W.completedBaseData.baseMap.toAlgebra
  letI := W.tower.stageCommRing W.tower.length
  letI := W.tower.stageAlgebra W.tower.length
  have hraw := finalRawEtaleAway_of_globalGenericEtale
    (V := V) (A := A) (B := B) (R := W.CompletedBase)
    (Terminal := W.tower.SemilocalStage W.tower.length)
    π ((W.coverLift.chosenPrime π).comap (algebraMap A B)) hGeneric
    W.terminalRawComparison
  have hfinal := EtaleAwayFromUniformizer.congr_uniformizer
    W.quadraticUniformizer_eq.symm hraw
  exact sectioned_finite_twoGroup_localCover_isFormallyEtale Pdesc W.completedBaseData W.tower
    W.localBranchComparison W.relativeData W.strictHenselianTriviality
    W.quadraticBaseData W.two_isUnit W.localizationInvariant W.tameInvariant
    W.productLocalization W.productEtaleFactor hfinal

/-- **Pointwise étaleness of the chosen branch at a Witt lift.** -/
theorem etaleAtPrime_of_wittLiftToCover
    {V : Type uV} {A : Type uA} {B : Type uB}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Module.Finite A B] [Algebra.FinitePresentation A B]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (W : WittLiftToCoverData V A B π hπ z Pdesc)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π) :
    letI := W.coverLift.chosenPrime_isPrime π hπ
    Verified.EtaleAtPrime A B (W.coverLift.chosenPrime π) := by
  letI := W.coverLift.chosenPrime_isPrime π hπ
  exact Verified.etaleAtPrime_of_formallyEtale_localRing (W.coverLift.chosenPrime π)
    (formallyEtaleLocalRing_of_wittLiftToCover W hGeneric)

/-- **Galois propagation from the chosen Witt-lift branch to every branch over
the same closed reduction prime.** -/
theorem all_primesOver_etale_of_wittLift
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (D : Verified.FiniteGaloisAlgebraData A B G)
    (W : WittLiftToCoverData V A B π hπ z Pdesc)
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = z.closedPrime π) :
    Verified.EtaleAtPrime A B q := by
  letI := W.coverLift.chosenPrime_isPrime π hπ
  letI := z.closedPrime_isPrime π hπ
  letI : Module.Finite A B := D.finite
  exact Verified.all_branches_etale_of_one D (W.coverLift.chosenPrime π) (W.coverLift.liesOver π)
    (etaleAtPrime_of_wittLiftToCover W hGeneric) q hq


/-- **Load-bearing consumption of the canonical Witt adapter** (Prompt §8).
Builds the Witt adapter with `WittLiftToCoverData.ofGlobalTwoGroupTower` from the
global two-group tower and immediately feeds it to the preferred completed-to-local
formal-étale theorem `formallyEtaleLocalRing_of_wittLiftToCover`, deriving formal
étaleness of the chosen local branch `A_p → B_q` at the Witt lift.  This witnesses
that the canonical raw-system constructor is actually consumed by the completed-to-
local chain. -/
theorem formallyEtaleLocalRing_of_globalTwoGroupTower
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    [Module.Finite A B] [Algebra.FinitePresentation A B]
    {CompletedBase : Type uR} [CommRing CompletedBase]
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    (Dquot : FiniteGroupQuotientData A B G)
    (T : TwoGroupTower B G)
    (w : CoverWittLiftPointData V A B z)
    (Dbase : letI := w.basePrime_isPrime π hπ;
      GSTCompletedLocalBaseData (Localization.AtPrime (w.basePrime π)) CompletedBase V)
    (hRestricts : letI := w.basePrime_isPrime π hπ;
      Dbase.localizedSection = (w.baseLocalMapToDVR π hπ).toRingHom)
    (posData : letI := w.basePrime_isPrime π hπ;
      letI := Dbase.local_R; letI := Dbase.henselian_R;
      letI := Dbase.baseMap.toAlgebra;
      CanonicalPositiveStageDecompositionData T (w.basePrime π) CompletedBase)
    (hTwoA : IsUnit (2 : A))
    (localBranchComparison :
      letI := w.basePrime_isPrime π hπ
      letI := w.chosenPrime_isPrime π hπ
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      letI : Algebra (Localization.AtPrime (w.basePrime π))
          (Localization.AtPrime (w.chosenPrime π)) :=
        Verified.locAlg A B (w.chosenPrime π)
      CompletedLocalCoverAdapter Dbase (Localization.AtPrime (w.chosenPrime π))
        (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA))
    (relativeData :
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      ∀ i, i < (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).length →
        RelativeAdjacentStandardData
          (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA) i)
    (strictHenselianTriviality :
      letI := Dbase.local_R
      StrictHenselianEtaleLocalTrivialityPackage.{uR, uR} CompletedBase)
    (quadraticBaseData :
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.evaluationAlgebra
      CompletedTowerQuadraticBaseData V CompletedBase)
    (localizationInvariant :
      LocalizationTameInvariantPackage.{max (max uR uB) uA, max (max uR uB) uA, uG})
    (tameInvariant :
      TameFiniteEtaleInvariantPackage.{uR, max (max uR uB) uA, uG})
    (productLocalization :
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      ∀ i,
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageCommRing i
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageAlgebra i
      let Pstage := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageDecomposition i
      letI := Pstage.indexFintype
      letI := fun j => Pstage.factor_commRing j
      letI := fun j => Pstage.factor_algebra j
      FiniteProductLocalizationPackage CompletedBase Pstage.Index Pstage.Factor
        quadraticBaseData.uniformizer)
    (productEtaleFactor :
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.local_R
      letI := Dbase.henselian_R
      letI := Dbase.evaluationAlgebra
      ∀ i,
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageCommRing i
      letI := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageAlgebra i
      let Pstage := (canonicalWittTower Dquot T z w π hπ Dbase hRestricts posData hTwoA).stageDecomposition i
      letI := Pstage.indexFintype
      letI := fun j => Pstage.factor_commRing j
      letI := fun j => Pstage.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap CompletedBase (Pstage.Factor j))
          quadraticBaseData.uniformizer).toAlgebra
      FiniteProductEtaleFactorPackage
        (Localization.Away quadraticBaseData.uniformizer) Pstage.Index
        (fun j => Localization.Away
          (algebraMap CompletedBase (Pstage.Factor j) quadraticBaseData.uniformizer)))
    (quadraticUniformizer_eq :
      letI := w.chosenPrime_isPrime π hπ
      let p := (w.chosenPrime π).comap (algebraMap A B)
      letI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
      letI := Dbase.domain_R
      letI := Dbase.ufd_R
      letI := Dbase.evaluationAlgebra
      quadraticBaseData.uniformizer =
        Dbase.baseMap (algebraMap V (Localization.AtPrime p) π))
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π) :
    letI := w.chosenPrime_isPrime π hπ
    letI := Verified.locAlg A B (w.chosenPrime π)
    Algebra.FormallyEtale
      (Localization.AtPrime ((w.chosenPrime π).comap (algebraMap A B)))
      (Localization.AtPrime (w.chosenPrime π)) :=
  formallyEtaleLocalRing_of_wittLiftToCover
    (WittLiftToCoverData.ofGlobalTwoGroupTower (Pdesc := Pdesc)
      Dquot T w Dbase hRestricts posData hTwoA localBranchComparison relativeData
      strictHenselianTriviality quadraticBaseData localizationInvariant tameInvariant
      productLocalization productEtaleFactor quadraticUniformizer_eq)
    hGeneric

end Conditional

end

end VasiuICM

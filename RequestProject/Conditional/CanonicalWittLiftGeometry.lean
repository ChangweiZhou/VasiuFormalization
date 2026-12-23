import RequestProject.Conditional.WittLiftToCoverAdapter

/-!
# Primitive canonical Witt-lift geometry

This module freezes the source-derived geometric input to the finite-level GST
argument.  It records only the primitive completed local construction and the
narrow standard comparison packages needed to construct the canonical Witt
adapter; the raw completed tower, its terminal comparison, and all étaleness
conclusions are derived internally.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open RawCompletedTwoGroupStageSystem

noncomputable section

universe uV uA uB uR uG
-- Lean 4.31: the relative-data field universe is no longer inferred; name it.
universe uRel

/-- **Oddness normalization for the source-derived finite-level GST theorem.**
The source's assumption that two is a unit in the DVR maps forward to the base
algebra.  No unit is reflected backward from a localization or completion. -/
theorem isUnit_two_base
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    (hTwoV : IsUnit (2 : V)) : IsUnit (2 : A) := by
  simpa only [map_ofNat] using! hTwoV.map (algebraMap V A)

/-- **Primitive canonical Witt-lift geometry underlying the source's completed
local argument.**  These are exactly the geometric constructions and narrow
standard packages consumed by `WittLiftToCoverData.ofGlobalTwoGroupTower`.
In particular, this structure does not contain an assembled raw tower, a Witt
adapter, a terminal raw comparison, or any étaleness conclusion. -/
structure CanonicalWittLiftGeometry
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    (Dquot : FiniteGroupQuotientData A B G) (T : TwoGroupTower B G)
    (π : V) (hπ : Irreducible π) (z : Open.WittLiftPointData V A)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (hTwoA : IsUnit (2 : A)) where
  /-- The primitive lift of the Witt point to the finite cover. -/
  coverLift : CoverWittLiftPointData V A B z
  /-- The completed strictly henselian base ring. -/
  CompletedBase : Type uR
  /-- Its commutative-ring structure. -/
  completedBaseCommRing : CommRing CompletedBase
  /-- The completed local-base construction. -/
  completedBaseData :
    letI := coverLift.basePrime_isPrime π hπ
    GSTCompletedLocalBaseData
      (Localization.AtPrime (coverLift.basePrime π)) CompletedBase V
  /-- The completed evaluation restricts to the Witt section. -/
  completedEvaluation_restricts :
    letI := coverLift.basePrime_isPrime π hπ
    completedBaseData.localizedSection =
      (coverLift.baseLocalMapToDVR π hπ).toRingHom
  /-- Henselian decompositions of the positive global stages. -/
  positiveStageDecomposition :
    letI := coverLift.basePrime_isPrime π hπ
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.baseMap.toAlgebra
    CanonicalPositiveStageDecompositionData
      T (coverLift.basePrime π) CompletedBase
  /-- The selected terminal branch comparison. -/
  localBranchComparison :
    letI := coverLift.basePrime_isPrime π hπ
    letI := coverLift.chosenPrime_isPrime π hπ
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    letI : Algebra (Localization.AtPrime (coverLift.basePrime π))
        (Localization.AtPrime (coverLift.chosenPrime π)) :=
      Verified.locAlg A B (coverLift.chosenPrime π)
    CompletedLocalCoverAdapter completedBaseData
      (Localization.AtPrime (coverLift.chosenPrime π))
      (canonicalWittTower Dquot T z coverLift π hπ completedBaseData
        completedEvaluation_restricts positiveStageDecomposition hTwoA)
  /-- Narrow standard data for each adjacent raw stage. -/
  relativeData :
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    ∀ i, i < (canonicalWittTower Dquot T z coverLift π hπ completedBaseData
      completedEvaluation_restricts positiveStageDecomposition hTwoA).length →
      RelativeAdjacentStandardData.{uRel, uR, uV, uG, max (max uA uB) uR, uR}
        (canonicalWittTower Dquot T z coverLift π hπ completedBaseData
          completedEvaluation_restricts positiveStageDecomposition hTwoA) i
  /-- Strict-henselian finite-étale triviality. -/
  strictHenselianTriviality :
    letI := completedBaseData.local_R
    StrictHenselianEtaleLocalTrivialityPackage.{uR, uR} CompletedBase
  /-- Standard quadratic-base input. -/
  quadraticBaseData :
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.evaluationAlgebra
    CompletedTowerQuadraticBaseData V CompletedBase
  /-- Standard localized invariant package. -/
  localizationInvariant :
    LocalizationTameInvariantPackage.{max (max uR uB) uA,
      max (max uR uB) uA, uG}
  /-- Standard tame finite-étale invariant package. -/
  tameInvariant :
    TameFiniteEtaleInvariantPackage.{uR, max (max uR uB) uA, uG}
  /-- Localization commutes with each finite stage product. -/
  productLocalization :
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    ∀ i,
    let CT := canonicalWittTower Dquot T z coverLift π hπ completedBaseData
      completedEvaluation_restricts positiveStageDecomposition hTwoA
    letI := CT.stageCommRing i
    letI := CT.stageAlgebra i
    let Pstage := CT.stageDecomposition i
    letI := Pstage.indexFintype
    letI := fun j => Pstage.factor_commRing j
    letI := fun j => Pstage.factor_algebra j
    FiniteProductLocalizationPackage CompletedBase Pstage.Index Pstage.Factor
      quadraticBaseData.uniformizer
  /-- Each localized product factor is finite étale. -/
  productEtaleFactor :
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.local_R
    letI := completedBaseData.henselian_R
    letI := completedBaseData.evaluationAlgebra
    ∀ i,
    let CT := canonicalWittTower Dquot T z coverLift π hπ completedBaseData
      completedEvaluation_restricts positiveStageDecomposition hTwoA
    letI := CT.stageCommRing i
    letI := CT.stageAlgebra i
    let Pstage := CT.stageDecomposition i
    letI := Pstage.indexFintype
    letI := fun j => Pstage.factor_commRing j
    letI := fun j => Pstage.factor_algebra j
    letI := fun j =>
      (Localization.awayMap (algebraMap CompletedBase (Pstage.Factor j))
        quadraticBaseData.uniformizer).toAlgebra
    FiniteProductEtaleFactorPackage
      (Localization.Away quadraticBaseData.uniformizer) Pstage.Index
      (fun j => Localization.Away
        (algebraMap CompletedBase (Pstage.Factor j)
          quadraticBaseData.uniformizer))
  /-- The quadratic parameter is the image of the source uniformizer. -/
  quadraticUniformizer_eq :
    letI := coverLift.basePrime_isPrime π hπ
    letI := coverLift.chosenPrime_isPrime π hπ
    let p := (coverLift.chosenPrime π).comap (algebraMap A B)
    letI : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
    letI := completedBaseData.domain_R
    letI := completedBaseData.ufd_R
    letI := completedBaseData.evaluationAlgebra
    quadraticBaseData.uniformizer =
      completedBaseData.baseMap
        (algebraMap V (Localization.AtPrime (coverLift.basePrime π)) π)

/-- **Canonical conversion of primitive geometry into the source's Witt
adapter.**  The raw tower, terminal comparison, and unit in the completion are
all produced by `WittLiftToCoverData.ofGlobalTwoGroupTower`. -/
noncomputable def CanonicalWittLiftGeometry.toWittLiftToCoverData
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A]
    {Dquot : FiniteGroupQuotientData A B G} {T : TwoGroupTower B G}
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    {hTwoA : IsUnit (2 : A)}
    (Geom : CanonicalWittLiftGeometry Dquot T π hπ z Pdesc hTwoA) :
    WittLiftToCoverData V A B π hπ z Pdesc := by
  letI := Geom.completedBaseCommRing
  exact WittLiftToCoverData.ofGlobalTwoGroupTower Dquot T Geom.coverLift
    Geom.completedBaseData Geom.completedEvaluation_restricts
    Geom.positiveStageDecomposition hTwoA Geom.localBranchComparison
    Geom.relativeData Geom.strictHenselianTriviality Geom.quadraticBaseData
    Geom.localizationInvariant Geom.tameInvariant Geom.productLocalization
    Geom.productEtaleFactor Geom.quadraticUniformizer_eq

/-- **Cover-lift formula for the primitive-geometry conversion.** -/
@[simp] theorem toWittLiftToCoverData_coverLift
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] [Group G] [Finite G] [MulSemiringAction G B]
    [SMulCommClass G A B] [IsNoetherianRing A]
    {Dquot : FiniteGroupQuotientData A B G} {T : TwoGroupTower B G}
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    {hTwoA : IsUnit (2 : A)}
    (Geom : CanonicalWittLiftGeometry Dquot T π hπ z Pdesc hTwoA) :
    Geom.toWittLiftToCoverData.coverLift = Geom.coverLift := by
  simp [CanonicalWittLiftGeometry.toWittLiftToCoverData]

/-- **Tower formula for the primitive-geometry conversion.** -/
@[simp] theorem toWittLiftToCoverData_tower
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] [Group G] [Finite G] [MulSemiringAction G B]
    [SMulCommClass G A B] [IsNoetherianRing A]
    {Dquot : FiniteGroupQuotientData A B G} {T : TwoGroupTower B G}
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    {hTwoA : IsUnit (2 : A)}
    (Geom : CanonicalWittLiftGeometry Dquot T π hπ z Pdesc hTwoA) :
    letI := Geom.completedBaseCommRing
    letI := Geom.coverLift.basePrime_isPrime π hπ
    letI := Geom.completedBaseData.local_R
    letI := Geom.completedBaseData.henselian_R
    letI := Geom.completedBaseData.evaluation.toAlgebra
    Geom.toWittLiftToCoverData.tower =
      canonicalWittTower Dquot T z Geom.coverLift π hπ
        Geom.completedBaseData Geom.completedEvaluation_restricts
        Geom.positiveStageDecomposition hTwoA := by
  simp [CanonicalWittLiftGeometry.toWittLiftToCoverData]

/-- **Length formula for the tower derived from primitive geometry.** -/
@[simp] theorem toWittLiftToCoverData_tower_length
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] [Group G] [Finite G] [MulSemiringAction G B]
    [SMulCommClass G A B] [IsNoetherianRing A]
    {Dquot : FiniteGroupQuotientData A B G} {T : TwoGroupTower B G}
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    {hTwoA : IsUnit (2 : A)}
    (Geom : CanonicalWittLiftGeometry Dquot T π hπ z Pdesc hTwoA) :
    letI := Geom.completedBaseCommRing
    letI := Geom.coverLift.basePrime_isPrime π hπ
    letI := Geom.completedBaseData.local_R
    letI := Geom.completedBaseData.henselian_R
    letI := Geom.completedBaseData.evaluation.toAlgebra
    letI := Geom.toWittLiftToCoverData.completedBaseCommRing
    letI := Geom.toWittLiftToCoverData.completedBaseData.local_R
    letI := Geom.toWittLiftToCoverData.completedBaseData.henselian_R
    letI := Geom.toWittLiftToCoverData.completedBaseData.evaluation.toAlgebra
    Geom.toWittLiftToCoverData.tower.length = T.n := by
  rfl

/-- **Stage formula for the tower derived from primitive geometry.** -/
@[simp] theorem toWittLiftToCoverData_tower_stage
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] [Group G] [Finite G] [MulSemiringAction G B]
    [SMulCommClass G A B] [IsNoetherianRing A]
    {Dquot : FiniteGroupQuotientData A B G} {T : TwoGroupTower B G}
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    {hTwoA : IsUnit (2 : A)}
    (Geom : CanonicalWittLiftGeometry Dquot T π hπ z Pdesc hTwoA) (i : ℕ) :
    letI := Geom.completedBaseCommRing
    letI := Geom.coverLift.basePrime_isPrime π hπ
    letI := Geom.completedBaseData.local_R
    letI := Geom.completedBaseData.henselian_R
    letI := Geom.completedBaseData.baseMap.toAlgebra
    letI := Geom.completedBaseData.evaluation.toAlgebra
    letI := Geom.toWittLiftToCoverData.completedBaseCommRing
    letI := Geom.toWittLiftToCoverData.completedBaseData.local_R
    letI := Geom.toWittLiftToCoverData.completedBaseData.henselian_R
    letI := Geom.toWittLiftToCoverData.completedBaseData.evaluation.toAlgebra
    Geom.toWittLiftToCoverData.tower.SemilocalStage i =
      CanonicalRawCompletedStage T (Geom.coverLift.basePrime π)
        Geom.CompletedBase i := by
  rfl

/-- **The chosen local branch is formally étale from primitive canonical
Witt-lift geometry.**  This only converts the geometry to the canonical adapter
and invokes the existing completed-to-local theorem. -/
theorem formallyEtaleLocalRing_of_canonicalWittLiftGeometry
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [IsNoetherianRing A] [Module.Finite A B] [Algebra.FinitePresentation A B]
    {Dquot : FiniteGroupQuotientData A B G} {T : TwoGroupTower B G}
    {π : V} {hπ : Irreducible π} {z : Open.WittLiftPointData V A}
    {Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR}}
    {hTwoA : IsUnit (2 : A)}
    (Geom : CanonicalWittLiftGeometry Dquot T π hπ z Pdesc hTwoA)
    (hGeneric : GenericallyEtaleAwayUniformizer V A B π) :
    letI := Geom.coverLift.chosenPrime_isPrime π hπ
    letI := Verified.locAlg A B (Geom.coverLift.chosenPrime π)
    Algebra.FormallyEtale
      (Localization.AtPrime
        ((Geom.coverLift.chosenPrime π).comap (algebraMap A B)))
      (Localization.AtPrime (Geom.coverLift.chosenPrime π)) :=
  by
    simpa [CanonicalWittLiftGeometry.toWittLiftToCoverData] using!
      formallyEtaleLocalRing_of_wittLiftToCover
        Geom.toWittLiftToCoverData hGeneric

end

end VasiuICM.Conditional

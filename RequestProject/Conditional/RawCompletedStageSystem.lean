import RequestProject.Conditional.DeconditionedCompletedTower
import RequestProject.Conditional.SelectedFactorMaps
import RequestProject.Conditional.ExcellentCompletedBaseChange

/-!
# Raw semilocal completed stages and selected local factors

This module separates the geometric construction of completed semilocal stage
algebras from the section-selected local tower.  The raw system contains only
rings, finite decompositions, maps, and compatible sections.  Locality,
normality, domainhood, finiteness, faithfulness, and selected transition maps are
derived after selecting factors.
-/

-- Lean 4.31: name the factor universe, which is no longer inferred for structure fields.
universe uF

namespace VasiuICM.Conditional

/-- **Raw completed semilocal stage system.**

These are the actual finite semilocal algebras before selecting the unique local
factor through which the compatible map to `V` factors.  The normal-factor
packages are standard product/retract inheritance facts, not conclusions about
étaleness. -/
structure RawCompletedStageSystem
    (R V : Type*) [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
    [CommRing V] [Algebra R V] [IsLocalRing V] where
  /-- Number of adjacent stages. -/
  length : ℕ
  /-- The raw finite semilocal algebra at each stage. -/
  SemilocalStage : ℕ → Type*
  /-- Commutative ring structures on raw stages. -/
  stageCommRing : ∀ i, CommRing (SemilocalStage i)
  /-- Algebra structures over the completed base. -/
  stageAlgebra : ∀ i, letI := stageCommRing i; Algebra R (SemilocalStage i)
  /-- Henselian product decompositions of the raw stages. -/
  stageDecomposition : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    HenselianFiniteAlgebraDecomposition.{_, _, uF} R (SemilocalStage i)
  /-- Functoriality of each factor decomposition under algebra automorphisms. -/
  stageFunctoriality : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    HenselianFactorFunctoriality (stageDecomposition i)
  /-- Standard normal-domain inheritance for every local factor. -/
  normalFactors : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    NormalLocalFactorPackage (stageDecomposition i)
  /-- Compatible sections to the local target. -/
  stageSection : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    SemilocalStage i →ₐ[R] V
  /-- Maps between adjacent raw stages. -/
  semilocalStageMap : ∀ i,
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    SemilocalStage i →ₐ[R] SemilocalStage (i + 1)
  /-- Raw transition maps preserve the sections. -/
  sectionCompatible : ∀ i,
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    (stageSection (i + 1)).comp (semilocalStageMap i) = stageSection i
  /-- The selected factor at stage zero is the completed base. -/
  zeroEquiv :
    let P := stageDecomposition 0
    let sec := stageSection 0
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    SelectedCompletedFactor (P := P) sec ≃ₐ[R] R

namespace RawCompletedStageSystem

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-- The section-selected local completed stage. -/
abbrev SelectedCompletedStage (T : RawCompletedStageSystem R V) (i : ℕ) : Type _ :=
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  SelectedCompletedFactor (P := P) (T.stageSection i)

/-! The bare raw system intentionally has no constructor for
`CompletedSelectedStageTowerData`: structural stage faithfulness is established
only after relative order-two standard data are supplied. -/

end RawCompletedStageSystem

end VasiuICM.Conditional
import RequestProject.Conditional.AE3QuotientEqualizerFlatness

/-!
# Root-cover quotient descent for corrected AE.3

This is the direct P2 bridge from source-shaped root/big-cell data to the
actual quotient-indexed descended affine group. It accepts neither a
caller-supplied Hopf closure on each component nor a flatness predicate for
the compatible-coordinate equalizer.

The remaining geometric input is precisely the full represented overlap
comparison: an equality of constructed pullbacks, not an independently chosen
local group or a conclusion-shaped descent predicate.
-/

namespace VasiuICM

universe u

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AE3RepresentedComponentPiClosure

open H0PrimeRootBigCell

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (pi : O) (hpi : Irreducible pi)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R0 R]
variable [IsScalarTower O R0 R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]
variable (G : PiLocalizedAE3Group.FreeSourceData O pi R0 M0)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)

/-- The component Hopf-closure family constructed from one source certificate
and its root-built covers, named once so downstream dependent types do not
repeatedly normalize the construction. -/
noncomputable def rootCoverHopfClosures
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s) :
    ∀ i : Chart, HasHopfClosure O pi hpi R0 R M0 G Chart I i :=
  hopfClosureFamily O pi hpi R0 R M0 G Chart I source covers

/-- Each root-built chart is smooth over its actual component base.  This is
the reusable geometric-to-flatness bridge used by the quotient descent. -/
theorem rootCover_chartSmooth
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (i : Chart) :
    Algebra.Smooth (componentBase I.ideal i)
      (closureInput O pi hpi R0 R M0 G Chart I i).closureQuotient := by
  letI : Algebra.FiniteType (componentBase I.ideal i)
      (closureInput O pi hpi R0 R M0 G Chart I i).closureQuotient :=
    inferInstance
  letI : Algebra.FinitePresentation (componentBase I.ideal i)
      (closureInput O pi hpi R0 R M0 G Chart I i).closureQuotient :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact (covers.cover i).smooth

/-- The actual quotient-indexed global affine group produced by a common
source root certificate, root-built component covers, and the one full
represented overlap comparison required by the two-chart source diagram. -/
noncomputable def descendedAffineGroupOfRootCoverFamily
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    (fullOverlap : FullBigCellEvidence O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers) left right) :
    AffineGroupHopf R := by
  let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
  let D : QuotientIndexedTwoChartDiagram O pi hpi R0 R M0 G Chart I h :=
    { left := left, right := right, exhaustive := exhaustive, fullOverlap := fullOverlap }
  letI : Algebra R D.coordinateEqualizer :=
    QuotientIndexedTwoChartDiagram.coordinateEqualizerAlgebra
      O pi hpi R0 R M0 G Chart I h D
  letI : Module.Flat R D.coordinateEqualizer :=
    D.coordinateEqualizer_flat_of_componentClosureSmooth
      O pi hpi R0 R M0 G Chart I h source.H0PrimeFlat
        (rootCover_chartSmooth O pi hpi R0 R M0 G Chart I covers)
  exact D.descendedAffineGroupOfFlat O pi hpi R0 R M0 G Chart I h

/-- Root-cover quotient descent with the full-overlap evidence constructed
from normalized root data, the represented SGA 3 big cell, and the named
source identifications with the two constructed pullbacks. -/
noncomputable def descendedAffineGroupOfRootCoverFamilyIdentifications
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : FullBigCellIdentifications O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      rootData bigCell) :
    AffineGroupHopf R :=
  descendedAffineGroupOfRootCoverFamily O pi hpi R0 R M0 G Chart I
    source covers left right exhaustive
    (FullBigCellEvidence.ofIdentifications O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      rootData bigCell ids)

/-- Root-cover quotient data on the source-ordered reduced-overlap path.  This
constructs the two-chart coordinate diagram from represented reduced SGA 3
evidence and the nilpotent-thickening theorem, without manufacturing
nonreduced `FullBigCellEvidence`. -/
noncomputable def reducedTwoChartDiagramOfRootCoverFamilyIdentifications
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O pi R0 R M0 Chart I
        G.toSourceData
        (toComponentClosureData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers))
        (commonAmbientData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
          left right)) :
    QuotientIndexedTwoChartReducedDiagram O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers) :=
  QuotientIndexedTwoChartReducedDiagram.ofRootCoverFamilyReducedIdentifications
    O pi hpi R0 R M0 G Chart I source covers left right exhaustive
    rootData bigCell ids thickening

/-- Root-cover quotient descent on the source-ordered reduced-overlap path.
This is the reduced analogue of
`descendedAffineGroupOfRootCoverFamilyIdentifications`: it consumes represented
reduced SGA 3 big-cell evidence and the nilpotent-thickening theorem directly,
proves flatness of the reduced coordinate equalizer from the root-cover
smoothness of the component closures, and then applies the reduced Hopf
descent construction. -/
noncomputable def descendedAffineGroupOfReducedRootCoverFamilyIdentifications
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O pi R0 R M0 Chart I
        G.toSourceData
        (toComponentClosureData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers))
        (commonAmbientData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
          left right)) :
    AffineGroupHopf R := by
  let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
  let D :
      QuotientIndexedTwoChartReducedDiagram O pi hpi R0 R M0 G Chart I h :=
    reducedTwoChartDiagramOfRootCoverFamilyIdentifications
      O pi hpi R0 R M0 G Chart I source covers left right exhaustive
      rootData bigCell ids thickening
  letI : Algebra R D.coordinateEqualizer :=
    QuotientIndexedTwoChartReducedDiagram.coordinateEqualizerAlgebra
      O pi hpi R0 R M0 G Chart I h D
  letI : Module.Flat R D.coordinateEqualizer :=
    D.coordinateEqualizer_flat_of_componentClosureSmooth
      O pi hpi R0 R M0 G Chart I h source.H0PrimeFlat
        (rootCover_chartSmooth O pi hpi R0 R M0 G Chart I covers)
  exact D.descendedAffineGroupOfFlat O pi hpi R0 R M0 G Chart I h

/-- Root-cover quotient descent effectivity on the source-ordered
reduced-overlap path.  This packages the actual descended affine group
together with its chartwise comultiplication, counit, and antipode
compatibilities over the source-correct quotient bases. -/
noncomputable def quotientIndexedAffineGroupDescentEffectivityOfReducedRootCoverFamilyIdentifications
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O pi R0 R M0 Chart I
        G.toSourceData
        (toComponentClosureData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers))
        (commonAmbientData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
          left right)) :
    QuotientIndexedTwoChartReducedDiagram.QuotientIndexedAffineGroupDescentEffectivity
      O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      (reducedTwoChartDiagramOfRootCoverFamilyIdentifications
        O pi hpi R0 R M0 G Chart I source covers left right exhaustive
        rootData bigCell ids thickening) := by
  let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
  let D :
      QuotientIndexedTwoChartReducedDiagram O pi hpi R0 R M0 G Chart I h :=
    reducedTwoChartDiagramOfRootCoverFamilyIdentifications
      O pi hpi R0 R M0 G Chart I source covers left right exhaustive
      rootData bigCell ids thickening
  letI : Algebra R D.coordinateEqualizer :=
    QuotientIndexedTwoChartReducedDiagram.coordinateEqualizerAlgebra
      O pi hpi R0 R M0 G Chart I h D
  letI : Module.Flat R D.coordinateEqualizer :=
    D.coordinateEqualizer_flat_of_componentClosureSmooth
      O pi hpi R0 R M0 G Chart I h source.H0PrimeFlat
        (rootCover_chartSmooth O pi hpi R0 R M0 G Chart I covers)
  exact D.quotientIndexedAffineGroupDescentEffectivityOfFlat
    O pi hpi R0 R M0 G Chart I h

end AE3RepresentedComponentPiClosure

end VasiuICM

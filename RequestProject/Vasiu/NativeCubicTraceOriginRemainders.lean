import RequestProject.Vasiu.NativeCubicTraceOriginLocalFormula
import RequestProject.Vasiu.NativeCubicTraceOpenScalars

/-! Actual regular remainders on the produced original origin neighbourhood.
P enumerates precisely the NONZERO kernel points in the period application;
the zero summand stays the original x,y and carries the strict pole. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic]
  (s : OriginParameterRing W)
  {ι : Type v} [Fintype ι] (P : ι → W.toAffine.Point)
  (hr : ∀ i, Set.range (originNeighborhoodInclusion W s ≫
    (affinePointTranslationIso W (P i)).hom) ⊆ Set.range (affineChartInclusion W))

/-- A=Σ(nonzero translates x)−Σ(nonzero kernel constants x). -/
def traceOriginRemainderX : OriginNeighborhoodRing W s :=
  (∑ i, traceRegularOpenCoordinateMap W (originNeighborhoodInclusion W s)
      (P i) (hr i) (affineX W)) -
    traceOpenBaseMap W (originNeighborhoodInclusion W s)
      (∑ i, affinePointXOrZero W (P i))

/-- B=Σ(nonzero translates y); the period short-model derivative trace has no
subtracted y constant. -/
def traceOriginRemainderY : OriginNeighborhoodRing W s :=
  ∑ i, traceRegularOpenCoordinateMap W (originNeighborhoodInclusion W s)
    (P i) (hr i) (affineY W)

/-- Literal final denominator in the original ring. -/
def nativeTraceOriginDenominator : OriginNeighborhoodRing W s :=
  traceOriginDenominator (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderY W s P hr)

/-- The actual second shrinking still contains the original origin. -/
theorem nativeTraceOriginDenominator_evaluation
    (hs : IsUnit (originParameterAugmentation W s)) :
    originNeighborhoodAugmentation W s hs (nativeTraceOriginDenominator W s P hr) = 1 :=
  traceOriginNeighborhoodDenominator_evaluation W s hs (traceOriginRemainderY W s P hr)

def nativeTraceOriginOutputU (d : ℕ) :
    Localization.Away (nativeTraceOriginDenominator W s P hr) :=
  traceOriginOutputU (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr) (d : OriginNeighborhoodRing W s)

def nativeTraceOriginOutputV (d : ℕ) :
    Localization.Away (nativeTraceOriginDenominator W s P hr) :=
  traceOriginOutputV (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderY W s P hr) (d : OriginNeighborhoodRing W s)

/-- Both actual target Y-chart candidates vanish at the original source origin.
A target-equation/generic-agreement theorem is still needed to turn them into
an actual target chart map, and is intentionally not claimed here. -/
theorem nativeTraceOriginOutput_at_origin
    (hs : IsUnit (originParameterAugmentation W s)) (d : ℕ) :
    let ε := traceOriginLocalizedEvaluation (originNeighborhoodAugmentation W s hs)
      (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
      (traceOriginRemainderY W s P hr)
      (traceOriginNeighborhoodU_evaluation W s hs)
      (traceOriginNeighborhoodD_evaluation W s hs)
    ε (nativeTraceOriginOutputU W s P hr d) = 0 ∧
      ε (nativeTraceOriginOutputV W s P hr d) = 0 :=
  traceOriginOutput_at_origin (originNeighborhoodAugmentation W s hs)
    (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
    (d : OriginNeighborhoodRing W s)
    (traceOriginNeighborhoodU_evaluation W s hs) (traceOriginNeighborhoodD_evaluation W s hs)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginDenominator_evaluation
#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginOutput_at_origin

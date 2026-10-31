import RequestProject.Vasiu.NativeCubicTraceOriginGenericCoordinates

/-! Exact generic images of the actual origin-regular remainder sections. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable {K : Type u} [Field K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic]
  (s : OriginParameterRing W) [Nontrivial (OriginNeighborhoodRing W s)]
local instance traceRemainderGenericSourceIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W
local instance traceRemainderGenericRingReduced : _root_.IsReduced (OriginNeighborhoodRing W s) := by
  apply (affine_isReduced_iff (CommRingCat.of (OriginNeighborhoodRing W s))).mp
  exact isReduced_of_isOpenImmersion (originNeighborhoodInclusion W s)
variable {ι : Type v} [Fintype ι] (P : ι → W.toAffine.Point)
  (hr : ∀ i, Set.range (originNeighborhoodInclusion W s ≫
    (affinePointTranslationIso W (P i)).hom) ⊆ Set.range (affineChartInclusion W))

 theorem traceOriginRemainderX_generic :
    traceOriginGenericEvaluation W s (traceOriginRemainderX W s P hr) =
      finiteNormalizedTranslationTraceX W P := by
  have hx : ∀ i, traceOriginGenericEvaluation W s
      (traceRegularOpenCoordinateMap W (originNeighborhoodInclusion W s)
        (P i) (hr i) (affineX W)) = translatedAffineX W (P i) := fun i =>
    RingHom.congr_fun (traceRegularOpenCoordinateMap_generic W
      (originNeighborhoodInclusion W s) (P i) (hr i)) (affineX W)
  have hc : ∀ c : K, traceOriginGenericEvaluation W s
      (traceOpenBaseMap W (originNeighborhoodInclusion W s) c) =
        nativeFunctionFieldConstant W c := fun c =>
    RingHom.congr_fun (traceOpenBaseMap_generic W (originNeighborhoodInclusion W s)) c
  simp only [traceOriginRemainderX,map_sub,map_sum,hx,hc,
    finiteNormalizedTranslationTraceX,finiteTranslationTraceX]

 theorem traceOriginRemainderY_generic :
    traceOriginGenericEvaluation W s (traceOriginRemainderY W s P hr) =
      finiteTranslationTraceY W P := by
  have hy : ∀ i, traceOriginGenericEvaluation W s
      (traceRegularOpenCoordinateMap W (originNeighborhoodInclusion W s)
        (P i) (hr i) (affineY W)) = translatedAffineY W (P i) := fun i =>
    RingHom.congr_fun (traceRegularOpenCoordinateMap_generic W
      (originNeighborhoodInclusion W s) (P i) (hr i)) (affineY W)
  simp only [traceOriginRemainderY,map_sum,hy,finiteTranslationTraceY]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceOriginRemainderX_generic
#print axioms VasiuICM.WeierstrassCubic.traceOriginRemainderY_generic

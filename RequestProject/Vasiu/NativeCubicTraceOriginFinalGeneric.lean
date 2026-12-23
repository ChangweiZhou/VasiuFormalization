import RequestProject.Vasiu.NativeCubicTraceOriginLocalizedGeometry
import RequestProject.Vasiu.NativeCubicTraceOriginGenericCoordinates

/-! Exact generic readbacks of the second original localization and its actual
Y-chart candidates. Both Nontrivial instances are produced by the original
origin augmentations; no new pole or comparison premise is used. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable {K : Type u} [Field K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic]
  (s : OriginParameterRing W) {ι : Type v} [Fintype ι]
  (P : ι → W.toAffine.Point)
  (hr : ∀ i, Set.range (originNeighborhoodInclusion W s ≫
    (affinePointTranslationIso W (P i)).hom) ⊆ Set.range (affineChartInclusion W))
  [Nontrivial (OriginNeighborhoodRing W s)] [Nontrivial (NativeTraceOriginFinalRing W s P hr)]
local instance traceFinalGenericSourceIntegral : IsIntegral (projectiveScheme W) := projectiveScheme_isIntegral W
local instance traceFinalGenericOriginReduced : _root_.IsReduced (OriginNeighborhoodRing W s) := by
  apply (affine_isReduced_iff (CommRingCat.of (OriginNeighborhoodRing W s))).mp
  exact isReduced_of_isOpenImmersion (originNeighborhoodInclusion W s)
local instance traceFinalGenericFinalReduced : _root_.IsReduced (NativeTraceOriginFinalRing W s P hr) := by
  apply (affine_isReduced_iff (CommRingCat.of (NativeTraceOriginFinalRing W s P hr))).mp
  exact isReduced_of_isOpenImmersion (nativeTraceOriginFinalInclusion W s P hr)

def nativeTraceOriginFinalGenericEvaluation : NativeTraceOriginFinalRing W s P hr →+*
    (projectiveScheme W).functionField :=
  genericAffineOpenEvaluation (nativeTraceOriginFinalInclusion W s P hr)

theorem nativeTraceOriginFinalGenericEvaluation_injective :
    Function.Injective (nativeTraceOriginFinalGenericEvaluation W s P hr) :=
  genericAffineOpenEvaluation_injective (nativeTraceOriginFinalInclusion W s P hr)

theorem nativeTraceOriginFinalGenericEvaluation_restrict :
    (nativeTraceOriginFinalGenericEvaluation W s P hr).comp (nativeTraceOriginFinalMap W s P hr) =
      traceOriginGenericEvaluation W s :=
  genericAffineOpenEvaluation_comp (originNeighborhoodInclusion W s)
    (nativeTraceOriginFinalInclusion W s P hr) (nativeTraceOriginFinalMap W s P hr) rfl

@[simp] theorem nativeTraceOriginFinalGenericEvaluation_map (r : OriginNeighborhoodRing W s) :
    nativeTraceOriginFinalGenericEvaluation W s P hr (nativeTraceOriginFinalMap W s P hr r) =
      traceOriginGenericEvaluation W s r :=
  RingHom.congr_fun (nativeTraceOriginFinalGenericEvaluation_restrict W s P hr) r

theorem nativeTraceOriginFinalGeneric_coordinates (d : ℕ)
    (hd : (d : (projectiveScheme W).functionField) ≠ 0) :
    let E := traceOriginGenericEvaluation W s
    let f := nativeTraceOriginFinalGenericEvaluation W s P hr
    let A := E (traceOriginRemainderX W s P hr)
    let B := E (traceOriginRemainderY W s P hr)
    ((d : (projectiveScheme W).functionField)⁻¹^2 *
      (nativeGenericAffineEvaluation W (affineX W) + A)) *
      f (nativeTraceOriginOutputV W s P hr d) = f (nativeTraceOriginOutputU W s P hr d) ∧
    ((d : (projectiveScheme W).functionField)⁻¹^3 *
      (nativeGenericAffineEvaluation W (affineY W) + B)) *
      f (nativeTraceOriginOutputV W s P hr d) = 1 := by
  let E := traceOriginGenericEvaluation W s
  let f := nativeTraceOriginFinalGenericEvaluation W s P hr
  let u := E (traceOriginNeighborhoodU W s)
  let D := E (traceOriginNeighborhoodD W s)
  let A := E (traceOriginRemainderX W s P hr)
  let B := E (traceOriginRemainderY W s P hr)
  let invL := f (traceOriginInverse (traceOriginNeighborhoodU W s)
    (traceOriginNeighborhoodD W s) (traceOriginRemainderY W s P hr))
  have hfmap : ∀ r : OriginNeighborhoodRing W s,
      f ((algebraMap (OriginNeighborhoodRing W s) (NativeTraceOriginFinalRing W s P hr) :
        OriginNeighborhoodRing W s →+* NativeTraceOriginFinalRing W s P hr) r) = E r := by
    intro r
    exact nativeTraceOriginFinalGenericEvaluation_map W s P hr r
  have hfloc : ∀ r : OriginNeighborhoodRing W s,
      f (traceOriginLocalizationMap (traceOriginNeighborhoodU W s)
        (traceOriginNeighborhoodD W s) (traceOriginRemainderY W s P hr) r) = E r := by
    intro r
    exact hfmap r
  have hL : (D + u^3*B)*invL = 1 := by
    have h := congrArg f (IsLocalization.Away.mul_invSelf
      (S := NativeTraceOriginFinalRing W s P hr) (nativeTraceOriginDenominator W s P hr))
    simpa only [map_mul,map_one,nativeTraceOriginDenominator,traceOriginDenominator,
      hfmap,hfloc,map_add,map_mul,map_pow] using! h
  have hU : f (nativeTraceOriginOutputU W s P hr d) =
      (d : (projectiveScheme W).functionField)*u*(D+u^2*A)*invL := by
    simp only [nativeTraceOriginOutputU,traceOriginOutputU,map_mul,
      hfmap,hfloc,map_add,map_mul,map_pow,map_natCast]
    rfl
  have hV : f (nativeTraceOriginOutputV W s P hr d) =
      (d : (projectiveScheme W).functionField)^3*u^3*invL := by
    simp only [nativeTraceOriginOutputV,traceOriginOutputV,map_mul,
      hfmap,hfloc,map_pow,map_natCast]
    rfl
  change _ * f (nativeTraceOriginOutputV W s P hr d) =
    f (nativeTraceOriginOutputU W s P hr d) ∧ _ * f (nativeTraceOriginOutputV W s P hr d) = 1
  rw [hU,hV]
  exact traceOrigin_generic_coordinates u D A B d
    (nativeGenericAffineEvaluation W (affineX W)) (nativeGenericAffineEvaluation W (affineY W))
    invL hd (traceOriginGenericEvaluation_coordinates W s).1
    (traceOriginGenericEvaluation_coordinates W s).2 hL

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginFinalGenericEvaluation_injective
#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginFinalGeneric_coordinates

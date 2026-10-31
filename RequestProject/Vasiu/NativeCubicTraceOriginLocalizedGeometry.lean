import RequestProject.Vasiu.NativeCubicTraceOriginRemainders

/-! The second actual principal localization at L contains the original
source origin. All maps are literal Spec maps on the same source chart. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
private theorem traceLocalizationInclusion_isOpen
    {R : Type u} [CommRing R] (t : R) {X : Scheme.{u}}
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away t))) ≫ j) := by
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away t)))) := IsOpenImmersion.of_isLocalization t
  infer_instance

variable {K : Type u} [Field K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic]
  (s : OriginParameterRing W) {ι : Type v} [Fintype ι]
  (P : ι → W.toAffine.Point)
  (hr : ∀ i, Set.range (originNeighborhoodInclusion W s ≫
    (affinePointTranslationIso W (P i)).hom) ⊆ Set.range (affineChartInclusion W))

abbrev NativeTraceOriginFinalRing := Localization.Away (nativeTraceOriginDenominator W s P hr)

def nativeTraceOriginFinalMap : OriginNeighborhoodRing W s →+* NativeTraceOriginFinalRing W s P hr :=
  algebraMap _ _

def nativeTraceOriginFinalInclusion :
    Spec (CommRingCat.of (NativeTraceOriginFinalRing W s P hr)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (nativeTraceOriginFinalMap W s P hr)) ≫
    originNeighborhoodInclusion W s

instance nativeTraceOriginFinalInclusion_isOpenImmersion :
    @IsOpenImmersion (Spec (CommRingCat.of (NativeTraceOriginFinalRing W s P hr)))
      (projectiveScheme W) (nativeTraceOriginFinalInclusion W s P hr) :=
  traceLocalizationInclusion_isOpen (nativeTraceOriginDenominator W s P hr)
    (originNeighborhoodInclusion W s)

def nativeTraceOriginFinalEvaluation (hs : IsUnit (originParameterAugmentation W s)) :
    NativeTraceOriginFinalRing W s P hr →+* K :=
  traceOriginLocalizedEvaluation (originNeighborhoodAugmentation W s hs)
    (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderY W s P hr)
    (traceOriginNeighborhoodU_evaluation W s hs)
    (traceOriginNeighborhoodD_evaluation W s hs)

@[simp] theorem nativeTraceOriginFinalEvaluation_map
    (hs : IsUnit (originParameterAugmentation W s)) (r : OriginNeighborhoodRing W s) :
    nativeTraceOriginFinalEvaluation W s P hr hs (nativeTraceOriginFinalMap W s P hr r) =
      originNeighborhoodAugmentation W s hs r := by
  exact traceOriginLocalizedEvaluation_map (originNeighborhoodAugmentation W s hs)
    (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderY W s P hr)
    (traceOriginNeighborhoodU_evaluation W s hs)
    (traceOriginNeighborhoodD_evaluation W s hs) r

/-- Exact original origin section factors through the actual final localization.
In particular its ring is nontrivial and its generic evaluation is available. -/
theorem nativeTraceOriginFinalEvaluation_source
    (hs : IsUnit (originParameterAugmentation W s)) :
    Spec.map (CommRingCat.ofHom (nativeTraceOriginFinalEvaluation W s P hr hs)) ≫
      nativeTraceOriginFinalInclusion W s P hr = yOriginSection W := by
  have hc : (nativeTraceOriginFinalEvaluation W s P hr hs).comp
      (nativeTraceOriginFinalMap W s P hr) = originNeighborhoodAugmentation W s hs := by
    ext r
    exact nativeTraceOriginFinalEvaluation_map W s P hr hs r
  rw [nativeTraceOriginFinalInclusion, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hc]
  change originNeighborhoodOrigin W s hs ≫ originNeighborhoodInclusion W s = _
  rw [originNeighborhoodOrigin_inclusion, yOriginSection_eq_zeroSection]

/-- The final augmentation preserves exactly the structural scalar map of the
original source scheme, rather than an unrelated algebra instance. -/
theorem nativeTraceOriginFinalEvaluation_base
    (hs : IsUnit (originParameterAugmentation W s)) :
    (nativeTraceOriginFinalEvaluation W s P hr hs).comp
      (traceOpenBaseMap W (nativeTraceOriginFinalInclusion W s P hr)) = RingHom.id K := by
  have hh : CommRingCat.ofHom
      ((nativeTraceOriginFinalEvaluation W s P hr hs).comp
        (traceOpenBaseMap W (nativeTraceOriginFinalInclusion W s P hr))) =
      CommRingCat.ofHom (RingHom.id K) := by
    apply Spec.map_injective
    change Spec.map (Spec.preimage (nativeTraceOriginFinalInclusion W s P hr ≫ structureMorphism W) ≫
      CommRingCat.ofHom (nativeTraceOriginFinalEvaluation W s P hr hs)) = _
    rw [Spec.map_comp]
    rw [Spec.map_preimage,← Category.assoc,nativeTraceOriginFinalEvaluation_source,
      yOriginSection_over]
    exact (Spec.map_id _).symm
  exact congrArg CommRingCat.Hom.hom hh

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginFinalEvaluation_source

#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginFinalEvaluation_base

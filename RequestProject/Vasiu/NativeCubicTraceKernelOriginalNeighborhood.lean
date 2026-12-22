import RequestProject.Vasiu.NativeCubicTraceKernelOpenChart

/-! The actual further principal open of the original source, obtained by
inverting the trace linear coefficient. The origin still factors through it. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {K : Type u} [Field K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic]
  (s : OriginParameterRing W) {ι : Type v} [Fintype ι]
  (P : ι → W.toAffine.Point)
  (hr : ∀ i, Set.range (originNeighborhoodInclusion W s ≫
    (affinePointTranslationIso W (P i)).hom) ⊆ Set.range (affineChartInclusion W))

def nativeTraceOriginLinearCoefficient (d : ℕ) : NativeTraceOriginFinalRing W s P hr :=
  traceOriginLinearCoefficient (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
    (d : OriginNeighborhoodRing W s)

abbrev NativeTraceKernelOriginRing (d : ℕ) : Type u :=
  TraceOriginKernelLocalized (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
    (d : OriginNeighborhoodRing W s)

instance nativeTraceKernelOriginalRingCommRing (d : ℕ) :
    CommRing (NativeTraceKernelOriginRing W s P hr d) :=
  inferInstanceAs (CommRing (TraceOriginKernelLocalized
    (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
    (d : OriginNeighborhoodRing W s)))

def nativeTraceKernelOriginRestriction (d : ℕ) :
    NativeTraceOriginFinalRing W s P hr →+* NativeTraceKernelOriginRing W s P hr d :=
  algebraMap
    (TraceOriginLocalized (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
      (traceOriginRemainderY W s P hr))
    (TraceOriginKernelLocalized (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
      (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
      (d : OriginNeighborhoodRing W s))

def nativeTraceKernelOriginInclusion (d : ℕ) :
    Spec (CommRingCat.of (NativeTraceKernelOriginRing W s P hr d)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (nativeTraceKernelOriginRestriction W s P hr d)) ≫
    nativeTraceOriginFinalInclusion W s P hr

private theorem kernelLocalizationInclusion_isOpen
    {R : Type u} [CommRing R] (t : R) {X : Scheme.{u}}
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away t))) ≫ j) := by
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away t)))) := IsOpenImmersion.of_isLocalization t
  infer_instance

instance nativeTraceKernelOriginInclusion_isOpenImmersion (d : ℕ) :
    @IsOpenImmersion (Spec (CommRingCat.of (NativeTraceKernelOriginRing W s P hr d)))
      (projectiveScheme W) (nativeTraceKernelOriginInclusion W s P hr d) :=
  kernelLocalizationInclusion_isOpen (nativeTraceOriginLinearCoefficient W s P hr d)
    (nativeTraceOriginFinalInclusion W s P hr)

theorem nativeTraceOriginLinearCoefficient_evaluation
    (hs : IsUnit (originParameterAugmentation W s)) (d : ℕ) :
    nativeTraceOriginFinalEvaluation W s P hr hs (nativeTraceOriginLinearCoefficient W s P hr d) =
      (d : K) := by
  exact (traceOriginLinearCoefficient_evaluation (originNeighborhoodAugmentation W s hs)
    (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
    (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
    (d : OriginNeighborhoodRing W s) (traceOriginNeighborhoodU_evaluation W s hs)
    (traceOriginNeighborhoodD_evaluation W s hs)).trans (map_natCast _ d)

def nativeTraceKernelOriginEvaluation (hs : IsUnit (originParameterAugmentation W s))
    (d : ℕ) (hd : (d : K) ≠ 0) : NativeTraceKernelOriginRing W s P hr d →+* K :=
  Localization.awayLift (nativeTraceOriginFinalEvaluation W s P hr hs)
    (nativeTraceOriginLinearCoefficient W s P hr d)
    (by rw [nativeTraceOriginLinearCoefficient_evaluation W s P hr hs d]
        exact isUnit_iff_ne_zero.mpr hd)

@[simp] theorem nativeTraceKernelOriginEvaluation_map
    (hs : IsUnit (originParameterAugmentation W s)) (d : ℕ) (hd : (d : K) ≠ 0)
    (r : NativeTraceOriginFinalRing W s P hr) :
    nativeTraceKernelOriginEvaluation W s P hr hs d hd
      (nativeTraceKernelOriginRestriction W s P hr d r) = nativeTraceOriginFinalEvaluation W s P hr hs r :=
  IsLocalization.Away.lift_eq
    (R := TraceOriginLocalized (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
      (traceOriginRemainderY W s P hr))
    (S := TraceOriginKernelLocalized (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
      (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
      (d : OriginNeighborhoodRing W s))
    (g := traceOriginLocalizedEvaluation (originNeighborhoodAugmentation W s hs)
      (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s) (traceOriginRemainderY W s P hr)
      (traceOriginNeighborhoodU_evaluation W s hs) (traceOriginNeighborhoodD_evaluation W s hs))
    (traceOriginLinearCoefficient (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s)
      (traceOriginRemainderX W s P hr) (traceOriginRemainderY W s P hr)
      (d : OriginNeighborhoodRing W s))
    (by rw [traceOriginLinearCoefficient_evaluation, map_natCast]
        exact isUnit_iff_ne_zero.mpr hd) r

theorem nativeTraceKernelOriginEvaluation_source
    (hs : IsUnit (originParameterAugmentation W s)) (d : ℕ) (hd : (d : K) ≠ 0) :
    Spec.map (CommRingCat.ofHom (nativeTraceKernelOriginEvaluation W s P hr hs d hd)) ≫
      nativeTraceKernelOriginInclusion W s P hr d = yOriginSection W := by
  have hc : (nativeTraceKernelOriginEvaluation W s P hr hs d hd).comp
      (nativeTraceKernelOriginRestriction W s P hr d) = nativeTraceOriginFinalEvaluation W s P hr hs := by
    ext r
    exact nativeTraceKernelOriginEvaluation_map W s P hr hs d hd r
  rw [nativeTraceKernelOriginInclusion, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hc, nativeTraceOriginFinalEvaluation_source]

/-- The actual first neighborhood augmentation kernel is the parameter used
by the trace formula, not an independently chosen regular parameter. -/
theorem nativeTraceFirstAugmentation_ker (hs : IsUnit (originParameterAugmentation W s)) :
    RingHom.ker (originNeighborhoodAugmentation W s hs) =
      Ideal.span ({traceOriginNeighborhoodU W s} : Set (OriginNeighborhoodRing W s)) :=
  originNeighborhoodAugmentation_ker W s hs
def nativeTraceFirstScalarMap : K →+* OriginNeighborhoodRing W s :=
  (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)).comp
    ((originParameterMap W).comp ((algebraMap K (YAffineRing W) : K →+* YAffineRing W)))

theorem nativeTraceFirstScalarMap_split (hs : IsUnit (originParameterAugmentation W s)) :
    (originNeighborhoodAugmentation W s hs).comp (nativeTraceFirstScalarMap W s) = RingHom.id K := by
  ext k
  change originNeighborhoodAugmentation W s hs
    (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)
      (originParameterMap W ((algebraMap K (YAffineRing W) : K →+* YAffineRing W) k))) = k
  rw [originNeighborhoodAugmentation_map]
  change originParameterAugmentation W
    (algebraMap (YAffineRing W) (OriginParameterRing W) ((algebraMap K (YAffineRing W) : K →+* YAffineRing W) k)) = k
  rw [originParameterAugmentation_map, yAugmentation_base]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeTraceKernelOriginEvaluation_source
#print axioms VasiuICM.WeierstrassCubic.nativeTraceOriginLinearCoefficient_evaluation
#print axioms VasiuICM.WeierstrassCubic.nativeTraceKernelOriginInclusion_isOpenImmersion

import RequestProject.Vasiu.PositiveDiagonalNativeTraceExtension
import RequestProject.Vasiu.NativeCubicTraceKernelOriginalNeighborhood
import RequestProject.Vasiu.PositiveDiagonalPeriodNonzeroKernelTerms
import RequestProject.Vasiu.PositiveDiagonalNativeOriginGenericTrace
import RequestProject.Vasiu.NativeCubicTraceOriginFinalGeneric
import RequestProject.Vasiu.NativeCubicTraceOriginTargetChart

/-! Literal original-origin assembly. The nonzero translated regular
neighbourhood, its two principal localizations, target equation and local
origin map are all produced. No pointedness or period comparison premise is
introduced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
open RationalExtension WeierstrassCubicYChart
local instance positiveDiagonalKernelSourceElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance positiveDiagonalKernelSourceIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

theorem exists_positiveDiagonalNativeTraceKernelOriginOpen
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
    (g : projectiveScheme (model J) ⟶
      projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)))
    (hgen : nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd) :
    ∃ c : Spec (CommRingCat.of ℂ) ⟶ pullback g
        (yOriginSection (model (positiveDiagonalPeriodHodge J d hd))),
      IsOpenImmersion c ∧ c ≫ pullback.fst _ _ = yOriginSection (model J) := by
  classical
  let W := model J
  let V := model (positiveDiagonalPeriodHodge J d hd)
  let P : {k : Fin d // k.val ≠ 0} → W.toAffine.Point :=
    fun k => uniformizationAddHom J ((k.val.val : ℂ)/(d : ℂ))
  have hP : ∀ k, P k ≠ 0 := fun k =>
    positiveDiagonalPeriod_kernelPoint_ne_zero J d hd k.val k.property
  obtain ⟨s,hs,hr⟩ := exists_traceOriginNeighborhood W P hP
  have hsu : IsUnit (originParameterAugmentation W s) := by rw [hs]; exact isUnit_one
  letI : Nontrivial (OriginNeighborhoodRing W s) :=
    (originNeighborhoodAugmentation W s hsu).domain_nontrivial
  let ε := nativeTraceOriginFinalEvaluation W s P hr hsu
  letI : Nontrivial (NativeTraceOriginFinalRing W s P hr) := ε.domain_nontrivial
  let j := nativeTraceOriginFinalInclusion W s P hr
  letI : IsOpenImmersion j := by dsimp only [j]; infer_instance
  letI : _root_.IsReduced (NativeTraceOriginFinalRing W s P hr) := by
    apply (affine_isReduced_iff (CommRingCat.of (NativeTraceOriginFinalRing W s P hr))).mp
    exact isReduced_of_isOpenImmersion j
  letI : Nonempty (Spec (CommRingCat.of (NativeTraceOriginFinalRing W s P hr))) := inferInstance
  let f := nativeTraceOriginFinalGenericEvaluation W s P hr
  let b := traceOpenBaseMap W j
  let u := nativeTraceOriginOutputU W s P hr d
  let v := nativeTraceOriginOutputV W s P hr d
  let X := periodNativeScaledTraceX J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ))
  let Y := periodNativeScaledTraceY J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ))
  have hdF : (d : (projectiveScheme W).functionField) ≠ 0 :=
    positiveDiagonalOrigin_degree_ne_zero J d hd
  have hxy := nativeTraceOriginFinalGeneric_coordinates W s P hr d hdF
  have hscaledX := positiveDiagonalOrigin_genericX J d hd s hr
  have hscaledY := positiveDiagonalOrigin_genericY J d hd s hr
  have hX : X * f v = f u := by
    dsimp only [X]
    rw [← hscaledX]
    exact hxy.1
  have hY : Y * f v = 1 := by
    dsimp only [Y]
    rw [← hscaledY]
    exact hxy.2
  have hb : f.comp b = nativeFunctionFieldConstant W :=
    traceOpenBaseMap_generic W j
  have hE : (V.map (f.comp b)).toAffine.Equation X Y := by
    rw [hb]
    exact positiveDiagonalNativeTrace_affineEquation J d hd
  have hf : Function.Injective f := nativeTraceOriginFinalGenericEvaluation_injective W s P hr
  let fy := traceOriginTargetYRingHom V b f hf u v X Y hE hX hY
  let l := Spec.map (CommRingCat.ofHom fy) ≫ inputYChartInclusion V
  have hc : positiveDiagonalNativeTraceGenericMap J d hd =
      genericPointLiftToNonemptyOpen j ≫ l := by
    have h := traceOriginTargetY_genericComparison V b f hf u v X Y hE hX hY
    have he : Spec.map (CommRingCat.ofHom f) = genericPointLiftToNonemptyOpen j :=
      genericAffineOpenEvaluation_spec j
    change Spec.map (CommRingCat.ofHom (negationAffineLift V (f.comp b) X Y hE)) ≫
      affineChartInclusion V =
      Spec.map (CommRingCat.ofHom fy ≫ CommRingCat.ofHom f) ≫ inputYChartInclusion V at h
    rw [Spec.map_comp,Category.assoc,he] at h
    simpa only [positiveDiagonalNativeTraceGenericMap,nativeFunctionFieldCoordinateGenericMap,
      nativeFunctionFieldCoordinateMap,hb] using h
  letI : Scheme.IsSeparated (projectiveScheme V) := by
    change Scheme.IsSeparated (Proj (degree V))
    infer_instance
  have hj : j ≫ g = l := global_extension_open_readback j g l (hgen.trans hc)
  let ε0 := originNeighborhoodAugmentation W s hsu
  let u0 := traceOriginNeighborhoodU W s
  let D0 := traceOriginNeighborhoodD W s
  let A0 := traceOriginRemainderX W s P hr
  let B0 := traceOriginRemainderY W s P hr
  let q0 : OriginNeighborhoodRing W s := d
  have hu0 : ε0 u0 = 0 := traceOriginNeighborhoodU_evaluation W s hsu
  have hD0 : ε0 D0 = 1 := traceOriginNeighborhoodD_evaluation W s hsu
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hq0 : ε0 q0 ≠ 0 := by simpa only [q0,map_natCast] using! hdC
  have hker0 : RingHom.ker ε0 = Ideal.span {u0} := nativeTraceFirstAugmentation_ker W s hsu
  have hfyU : fy (affineU V) = traceOriginOutputU u0 D0 A0 B0 q0 :=
    traceOriginTargetYRingHom_U V b f hf u v X Y hE hX hY
  have hfyV : fy (affineV V) = traceOriginOutputV u0 D0 B0 q0 :=
    traceOriginTargetYRingHom_V V b f hf u v X Y hE hX hY
  let b0 := nativeTraceFirstScalarMap W s
  have hb0 : ε0.comp b0 = RingHom.id ℂ := nativeTraceFirstScalarMap_split W s hsu
  let j2 := nativeTraceKernelOriginInclusion W s P hr d
  let fy2 := traceOriginKernelTargetMap V u0 D0 A0 B0 q0 fy
  let e := traceOriginKernelPointPullbackIso V ε0 u0 D0 A0 B0 q0 hu0 hD0 hq0 hker0
    fy hfyU hfyV b0 hb0
  have hj2 : j2 ≫ g = Spec.map (CommRingCat.ofHom fy2) ≫ inputYChartInclusion V := by
    change (Spec.map (CommRingCat.ofHom (nativeTraceKernelOriginRestriction W s P hr d)) ≫ j) ≫ g = _
    rw [Category.assoc,hj]
    change Spec.map (CommRingCat.ofHom (nativeTraceKernelOriginRestriction W s P hr d)) ≫
      (Spec.map (CommRingCat.ofHom fy) ≫ inputYChartInclusion V) = _
    rw [← Category.assoc,← Spec.map_comp]
    rfl
  let c := nativeTraceKernelPointChart W V g j2 fy2 hj2 e
  refine ⟨c, inferInstance, ?_⟩
  apply nativeTraceKernelPointChart_source W V g j2 fy2 hj2 e
    (traceOriginKernelEvaluation ε0 u0 D0 A0 B0 q0 hu0 hD0 hq0)
  · exact traceOriginKernelPointPullbackIso_fst V ε0 u0 D0 A0 B0 q0 hu0 hD0 hq0 hker0
      fy hfyU hfyV b0 hb0
  · exact nativeTraceKernelOriginEvaluation_source W s P hr hsu d hdC

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_positiveDiagonalNativeTraceKernelOriginOpen

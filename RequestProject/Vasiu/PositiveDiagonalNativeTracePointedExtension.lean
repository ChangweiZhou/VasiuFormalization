import RequestProject.Vasiu.PositiveDiagonalNativeTraceExtension
import RequestProject.Vasiu.PositiveDiagonalPeriodNonzeroKernelTerms
import RequestProject.Vasiu.PositiveDiagonalNativeOriginGenericTrace
import RequestProject.Vasiu.NativeCubicTraceOriginFinalGeneric
import RequestProject.Vasiu.NativeCubicTraceOriginTargetChart

/-! Literal original-origin assembly. The nonzero translated regular
neighbourhood, its two principal localizations, target equation and local
origin map are all produced. No pointedness or period comparison premise is
introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
open RationalExtension WeierstrassCubicYChart
local instance positiveDiagonalPointedSourceElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance positiveDiagonalPointedSourceIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

theorem exists_positiveDiagonalNativeTracePointedExtension
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    ∃ g : projectiveScheme (model J) ⟶
        projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)),
      g ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) =
        structureMorphism (model J) ∧
      nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd ∧
      yOriginSection (model J) ≫ g = yOriginSection (model (positiveDiagonalPeriodHodge J d hd)) := by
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
  have hεb : ε.comp b = RingHom.id ℂ := nativeTraceOriginFinalEvaluation_base W s P hr hsu
  have hεuv : ε u = 0 ∧ ε v = 0 := nativeTraceOriginOutput_at_origin W s P hr hsu d
  have hεfy : ε.comp fy = yOriginRingHom V :=
    traceOriginTargetY_originEvaluation V b f hf u v X Y hE hX hY ε hεb hεuv.1 hεuv.2
  have htarget : Spec.map (CommRingCat.ofHom ε) ≫ l = yOriginSection V := by
    change Spec.map (CommRingCat.ofHom ε) ≫
      (Spec.map (CommRingCat.ofHom fy) ≫ inputYChartInclusion V) = _
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hεfy]
    rfl
  obtain ⟨g,hg,hgen⟩ := exists_positiveDiagonalNativeTraceExtension J d hd
  refine ⟨g,hg,hgen,?_⟩
  letI : Scheme.IsSeparated (projectiveScheme V) := by
    change Scheme.IsSeparated (Proj (degree V))
    infer_instance
  exact global_extension_section_readback j g l (hgen.trans hc)
    (Spec.map (CommRingCat.ofHom ε)) (yOriginSection W) (yOriginSection V)
    (nativeTraceOriginFinalEvaluation_source W s P hr hsu) htarget

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_positiveDiagonalNativeTracePointedExtension

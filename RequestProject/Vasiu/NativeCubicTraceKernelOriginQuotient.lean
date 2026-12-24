import RequestProject.Vasiu.NativeCubicTraceKernelLocalization

/-! Scheme-theoretic local kernel identification after the produced C-shrink.
The target is the literal original Weierstrass Y-chart and original origin.
The ring map readbacks below are discharged by traceOriginTargetYRingHom_U/V;
they are not a kernel reducedness or étaleness assumption. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R K : Type u} [CommRing R] [Field K]
  (V : WeierstrassCurve K) (ε : R →+* K) (u D A B q : R)
  (hu : ε u = 0) (hD : ε D = 1) (hq : ε q ≠ 0)
  (hker : RingHom.ker ε = Ideal.span {u})
  (θ : YAffineRing V →+* TraceOriginLocalized u D B)
  (hU : θ (affineU V) = traceOriginOutputU u D A B q)
  (hV : θ (affineV V) = traceOriginOutputV u D B q)

def traceOriginKernelTargetMap : YAffineRing V →+* TraceOriginKernelLocalized u D A B q :=
  (algebraMap _ _).comp θ

include hU hV in
theorem traceOriginKernelTargetMap_ideal :
    (nativeYOriginIdeal V).map (traceOriginKernelTargetMap V u D A B q θ) =
      Ideal.span ({(algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
        (traceOriginLocalizationMap u D B u))} : Set (TraceOriginKernelLocalized u D A B q)) := by
  rw [nativeYOriginIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span ({algebraMap _ _ (θ (affineU V)),
    algebraMap _ _ (θ (affineV V))} : Set (TraceOriginKernelLocalized u D A B q)) = _
  rw [hU,hV]
  exact traceOriginKernel_coordinateIdeal u D A B q

include hker hU hV in
theorem traceOriginKernelTargetMap_ideal_eq_ker :
    (nativeYOriginIdeal V).map (traceOriginKernelTargetMap V u D A B q θ) =
      RingHom.ker (traceOriginKernelEvaluation ε u D A B q hu hD hq) := by
  rw [traceOriginKernelTargetMap_ideal V u D A B q θ hU hV,
    traceOriginKernelEvaluation_ker ε u D A B q hu hD hq hker]

/-- A split original scalar map proves the further augmentation is surjective;
no rational point is substituted for the original augmentation. -/
theorem traceOriginKernelEvaluation_surjective (b : K →+* R)
    (hb : ε.comp b = RingHom.id K) :
    Function.Surjective (traceOriginKernelEvaluation ε u D A B q hu hD hq) := by
  intro k
  refine ⟨algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
    (traceOriginLocalizationMap u D B (b k)), ?_⟩
  have ht : IsUnit ((traceOriginLocalizedEvaluation ε u D B hu hD)
      (traceOriginLinearCoefficient u D A B q)) := by
    rw [traceOriginLinearCoefficient_evaluation ε u D A B q hu hD]
    exact isUnit_iff_ne_zero.mpr hq
  have hmap := IsLocalization.Away.lift_eq (S := TraceOriginKernelLocalized u D A B q) (traceOriginLinearCoefficient u D A B q)
    ht (traceOriginLocalizationMap u D B (b k))
  exact hmap.trans ((traceOriginLocalizedEvaluation_map ε u D B hu hD (b k)).trans
    (RingHom.congr_fun hb k))

/-- The literal local origin fiber is exactly Spec K, scheme-theoretically.
The quotient is by the mapped ORIGINAL target origin ideal. -/
def traceOriginKernelQuotientEquiv (b : K →+* R) (hb : ε.comp b = RingHom.id K) :
    NativeYOriginPullbackRing V (traceOriginKernelTargetMap V u D A B q θ) ≃+* K :=
  (Ideal.quotEquivOfEq (traceOriginKernelTargetMap_ideal_eq_ker
    V ε u D A B q hu hD hq hker θ hU hV)).trans
    ((traceOriginKernelEvaluation ε u D A B q hu hD hq).quotientKerEquivOfSurjective
      (traceOriginKernelEvaluation_surjective ε u D A B q hu hD hq b hb))

theorem traceOriginKernelQuotientEquiv_mk (b : K →+* R)
    (hb : ε.comp b = RingHom.id K) (r : TraceOriginKernelLocalized u D A B q) :
    traceOriginKernelQuotientEquiv V ε u D A B q hu hD hq hker θ hU hV b hb
      (nativeYOriginPullbackQuotient V (traceOriginKernelTargetMap V u D A B q θ) r) =
        traceOriginKernelEvaluation ε u D A B q hu hD hq r := by
  dsimp only [traceOriginKernelQuotientEquiv, RingEquiv.trans_apply,
    nativeYOriginPullbackQuotient]
  rw [Ideal.quotEquivOfEq_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk
    (traceOriginKernelEvaluation_surjective ε u D A B q hu hD hq b hb) r

def traceOriginKernelPointPullbackIso (b : K →+* R) (hb : ε.comp b = RingHom.id K) :
    Spec (CommRingCat.of K) ≅
      pullback (Spec.map (CommRingCat.ofHom (traceOriginKernelTargetMap V u D A B q θ)) ≫
        inputYChartInclusion V) (yOriginSection V) :=
  Scheme.Spec.mapIso (traceOriginKernelQuotientEquiv
    V ε u D A B q hu hD hq hker θ hU hV b hb).toCommRingCatIso.op ≪≫
      nativeYOriginProjectivePullbackIso V (traceOriginKernelTargetMap V u D A B q θ)

@[reassoc] theorem traceOriginKernelPointPullbackIso_fst (b : K →+* R)
    (hb : ε.comp b = RingHom.id K) :
    (traceOriginKernelPointPullbackIso V ε u D A B q hu hD hq hker θ hU hV b hb).hom ≫
      pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (traceOriginKernelEvaluation ε u D A B q hu hD hq)) := by
  simp only [traceOriginKernelPointPullbackIso, Iso.trans_hom, Category.assoc,
    nativeYOriginProjectivePullbackIso_fst]
  change Spec.map (CommRingCat.ofHom (traceOriginKernelQuotientEquiv
    V ε u D A B q hu hD hq hker θ hU hV b hb).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (nativeYOriginPullbackQuotient V
        (traceOriginKernelTargetMap V u D A B q θ))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  exact traceOriginKernelQuotientEquiv_mk V ε u D A B q hu hD hq hker θ hU hV b hb r
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceOriginKernelTargetMap_ideal_eq_ker
#print axioms VasiuICM.WeierstrassCubic.traceOriginKernelPointPullbackIso
#print axioms VasiuICM.WeierstrassCubic.traceOriginKernelPointPullbackIso_fst

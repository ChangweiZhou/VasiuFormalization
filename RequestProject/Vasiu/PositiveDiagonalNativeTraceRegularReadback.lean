import RequestProject.Vasiu.PositiveDiagonalNativeTraceExtension
import RequestProject.Vasiu.NativeCubicCoordinateLiftReadback
import RequestProject.Vasiu.NativeCubicOpenSectionAlgebraPoint
import RequestProject.Vasiu.NativeCubicTraceCommonAffineOpen
import RequestProject.Vasiu.PeriodNativeRegularCoordinateReadback
import RequestProject.Vasiu.PeriodNativeTraceNormalization
import RequestProject.Vasiu.PeriodTraceRegularSumReadback
import RequestProject.Vasiu.PeriodTraceRegularResidualTransfer
import RequestProject.Vasiu.PositiveDiagonalPeriodFinitePoleLocus

/-! Actual regular-open point readback for any proper extension of the exact
native trace generic map. The original open and all coordinate comparisons
are produced; no pointwise period comparison is a premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic RationalExtension
local instance traceRegularReadbackModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance traceRegularReadbackSourceIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

 theorem exists_positiveDiagonalNativeTrace_regular_readback
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
    (g : projectiveScheme (model J) ⟶ projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)))
    (hg : nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd) :
    ∃ A : CommRingCat, ∃ j : Spec A ⟶ projectiveScheme (model J),
      IsOpenImmersion j ∧ Nonempty (Spec A) ∧
      ∀ Q : (model J).toAffine.Point,
        Set.range (affinePointToSection (model J) Q).val ⊆ Set.range j →
        (affinePointToSection (model J) Q).val ≫ g =
          (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
            (positiveDiagonalPeriodCurvePointHom J d hd Q)).val := by
  classical
  let t : Fin d → ℂ := fun k => (k.val:ℂ)/(d:ℂ)
  obtain ⟨A,j,hj,hgenmem,hr⟩ := exists_traceCommonAffineOpen (model J)
    (fun k : Fin d => uniformizationAddHom J (t k))
  letI : IsOpenImmersion j := hj
  letI : Nonempty (Spec A) := ⟨hgenmem.choose⟩
  letI : IsDomain A := traceOpen_isDomain (model J) j hgenmem
  letI : _root_.IsReduced A :=
    (affine_isReduced_iff A).mp (isReduced_of_isOpenImmersion j)
  letI : Algebra ℂ A := (traceOpenBaseMap (model J) j).toAlgebra
  letI : Algebra.FiniteType ℂ A := traceOpenBaseMap_finiteType (model J) j
  let x : Fin d → A := fun k => traceRegularOpenCoordinateMap (model J) j
    (uniformizationAddHom J (t k)) (hr k) (affineX (model J))
  let y : Fin d → A := fun k => traceRegularOpenCoordinateMap (model J) j
    (uniformizationAddHom J (t k)) (hr k) (affineY (model J))
  let X : A := periodRegularTraceX J d x
  let Y : A := periodRegularTraceY d y
  have hreadback : ∀ f : A →ₐ[ℂ] ℂ, ∃ z : ℂ,
      (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd) ∧
      f X = positiveDiagonalPeriodTraceX J d z ∧
      f Y = positiveDiagonalPeriodTraceY J d z := by
    intro f
    let s := traceOpenAlgPointSection (model J) j f
    obtain ⟨z,hz⟩ := periodNativeSection_exists_parameter J s
    have hs : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j =
        (affinePointToSection (model J) (uniformizationAddHom J z)).val :=
      (congrArg Subtype.val hz).symm
    have hcoords := fun k : Fin d => periodNativeRegularCoordinateReadback
      J j (t k) (hr k) f.toRingHom z hs
    refine ⟨z,positiveDiagonalPeriod_target_not_mem_of_all_shifts J d hd z
      (fun k => (hcoords k).1),?_,?_⟩
    · exact periodRegularTraceX_readback J d hd x f z (fun k => (hcoords k).2.1)
    · exact periodRegularTraceY_readback J d y f z (fun k => (hcoords k).2.2)
  have hA := periodTrace_regular_coordinate_equation J d hd A X Y hreadback
  let E := genericAffineOpenEvaluation j
  have hc : ∀ c : ℂ, E (algebraMap ℂ A c) = nativeFunctionFieldConstant (model J) c := by
    intro c
    exact RingHom.congr_fun (traceOpenBaseMap_generic (model J) j) c
  have hx : ∀ k, E (x k) = translatedAffineX (model J) (uniformizationAddHom J (t k)) := by
    intro k
    exact RingHom.congr_fun (traceRegularOpenCoordinateMap_generic (model J) j
      (uniformizationAddHom J (t k)) (hr k)) (affineX (model J))
  have hy : ∀ k, E (y k) = translatedAffineY (model J) (uniformizationAddHom J (t k)) := by
    intro k
    exact RingHom.congr_fun (traceRegularOpenCoordinateMap_generic (model J) j
      (uniformizationAddHom J (t k)) (hr k)) (affineY (model J))
  have hX : E X = periodNativeScaledTraceX J d t := by
    simp only [X,periodRegularTraceX,map_mul,map_sub,map_sum,hc,hx,
      periodNativeScaledTraceX,periodNativeTraceX,finiteNormalizedTranslationTraceX,
      finiteTranslationTraceX,periodNative_affinePointXOrZero]
    rfl
  have hY : E Y = periodNativeScaledTraceY J d t := by
    simp only [Y,periodRegularTraceY,map_mul,map_sum,hc,hy,
      periodNativeScaledTraceY,periodNativeTraceY,finiteTranslationTraceY]
  let V := model (positiveDiagonalPeriodHodge J d hd)
  let b := traceOpenBaseMap (model J) j
  have hlocal : (V.map b).toAffine.Equation X Y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa only [V,model,WeierstrassCurve.map,map_zero,zero_mul,add_zero] using! hA
  let l := Spec.map (CommRingCat.ofHom (negationAffineLift V b X Y hlocal)) ≫ affineChartInclusion V
  have hcomp : E.comp (negationAffineLift V b X Y hlocal) =
      nativeFunctionFieldCoordinateMap (model J) V
        (periodNativeScaledTraceX J d t) (periodNativeScaledTraceY J d t)
        (positiveDiagonalNativeTrace_affineEquation J d hd) := by
    apply coordinateLift_comp_readback V b (nativeFunctionFieldConstant (model J)) E X Y
      (periodNativeScaledTraceX J d t) (periodNativeScaledTraceY J d t) hlocal
      (positiveDiagonalNativeTrace_affineEquation J d hd)
    · exact traceOpenBaseMap_generic (model J) j
    · exact hX
    · exact hY
  have hlgen : genericPointLiftToNonemptyOpen j ≫ l = positiveDiagonalNativeTraceGenericMap J d hd := by
    rw [← genericAffineOpenEvaluation_spec j]
    change Spec.map (CommRingCat.ofHom E) ≫
      (Spec.map (CommRingCat.ofHom (negationAffineLift V b X Y hlocal)) ≫ affineChartInclusion V) = _
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hcomp]
    rfl
  have hlocalread : j ≫ g = l :=
    nativeFunctionFieldCoordinateExtension_open_readback (model J) V
      (periodNativeScaledTraceX J d t) (periodNativeScaledTraceY J d t)
      (positiveDiagonalNativeTrace_affineEquation J d hd) j g l hg hlgen
  refine ⟨A,j,hj,inferInstance,?_⟩
  intro Q hQ
  obtain ⟨a,ha⟩ := exists_openSection_algebraPoint (model J) j (affinePointToSection (model J) Q) hQ
  obtain ⟨z,hz⟩ := uniformizationAddHom_surjective J Q
  have hs : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j =
      (affinePointToSection (model J) (uniformizationAddHom J z)).val := by simpa only [hz] using! ha
  have hcoords := fun k : Fin d => periodNativeRegularCoordinateReadback
    J j (t k) (hr k) a.toRingHom z hs
  have hnonkernel := positiveDiagonalPeriod_target_not_mem_of_all_shifts J d hd z
    (fun k => (hcoords k).1)
  have hax : a X = (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*z) :=
    (periodRegularTraceX_readback J d hd x a z (fun k => (hcoords k).2.1)).trans
      (positiveDiagonalPeriodTraceX_eq J d hd z)
  have hay : a Y = (periodPair (positiveDiagonalPeriodHodge J d hd)).derivWeierstrassP ((d:ℂ)*z)/2 :=
    (periodRegularTraceY_readback J d y a z (fun k => (hcoords k).2.2)).trans
      (positiveDiagonalPeriodTraceY_eq J d hd z hnonkernel)
  have hb : a.toRingHom.comp b = RingHom.id ℂ := by ext c; exact a.commutes c
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (periodPair_discriminantNeZero (positiveDiagonalPeriodHodge J d hd)).weierstrassCurveFLT_Δ_ne_zero).mp
    ((periodPair (positiveDiagonalPeriodHodge J d hd)).equation_weierstrassP_FLT hnonkernel)
  have he : uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) ((d:ℂ)*z) = .some _ _ hns :=
    (periodPair (positiveDiagonalPeriodHodge J d hd)).toPoint_of_notMem
      (periodPair_discriminantNeZero (positiveDiagonalPeriodHodge J d hd)) hnonkernel
  rw [← ha,Category.assoc,hlocalread]
  have hpoint := coordinateLift_point_readback V b a.toRingHom X Y hlocal hns hb hax hay
  simpa only [← hz,positiveDiagonalPeriodCurvePointHom_uniformization,he] using! hpoint

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_positiveDiagonalNativeTrace_regular_readback

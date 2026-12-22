import RequestProject.Vasiu.NativeCubicTraceCommonAffineOpen
import RequestProject.Vasiu.NativeCubicTraceOpenScalars
import RequestProject.Vasiu.PeriodNativeRegularCoordinateReadback
import RequestProject.Vasiu.PeriodNativeTraceNormalization
import RequestProject.Vasiu.PeriodTraceRegularSumReadback
import RequestProject.Vasiu.PeriodTraceRegularResidualTransfer
import RequestProject.Vasiu.PositiveDiagonalPeriodFinitePoleLocus

/-! Actual target Weierstrass equation in the ORIGINAL source function field.
All regular-open rings, points, scalar actions and coordinate readbacks are
produced. No target equation or analytic algebraicity premise is supplied.
Proper scheme extension of the resulting generic point remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic RationalExtension
local instance positiveDiagonalNativeTraceModelElliptic (J : HodgeDomain) :
    (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance positiveDiagonalNativeTraceSourceIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

 theorem positiveDiagonalNativeTrace_equation
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    (periodNativeScaledTraceY J d (fun k : Fin d => (k.val:ℂ)/(d:ℂ)))^2 =
      (periodNativeScaledTraceX J d (fun k : Fin d => (k.val:ℂ)/(d:ℂ)))^3 +
      nativeFunctionFieldConstant (model J)
        (model (positiveDiagonalPeriodHodge J d hd)).a₄ *
        periodNativeScaledTraceX J d (fun k : Fin d => (k.val:ℂ)/(d:ℂ)) +
      nativeFunctionFieldConstant (model J)
        (model (positiveDiagonalPeriodHodge J d hd)).a₆ := by
  classical
  let t : Fin d → ℂ := fun k => (k.val:ℂ)/(d:ℂ)
  obtain ⟨A,j,hj,hg,hr⟩ := exists_traceCommonAffineOpen (model J)
    (fun k : Fin d => uniformizationAddHom J (t k))
  letI : IsOpenImmersion j := hj
  letI : Nonempty (Spec A) := ⟨hg.choose⟩
  letI : IsDomain A := traceOpen_isDomain (model J) j hg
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
  simpa only [map_add,map_mul,map_pow,hX,hY,hc] using! congrArg E hA

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_equation

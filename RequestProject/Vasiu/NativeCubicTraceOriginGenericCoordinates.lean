import RequestProject.Vasiu.NativeCubicTraceOriginRemainders
import RequestProject.Vasiu.GenericAffineOpenEvaluationRestriction

/-! Original strict leading-coordinate identities in the SAME source function
field after restriction to the actual origin neighbourhood. Nontriviality of
this neighbourhood is supplied by its constructed origin augmentation. No pole
or analytic matching premise is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open RationalExtension WeierstrassCubicYChart
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
  (s : OriginParameterRing W) [Nontrivial (OriginNeighborhoodRing W s)]
local instance traceOriginGenericSourceIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W
local instance traceOriginGenericRingReduced : _root_.IsReduced (OriginNeighborhoodRing W s) := by
  apply (affine_isReduced_iff (CommRingCat.of (OriginNeighborhoodRing W s))).mp
  exact isReduced_of_isOpenImmersion (originNeighborhoodInclusion W s)
local instance traceOriginGenericYNontrivial : Nontrivial (YAffineRing W) :=
  (yOriginRingHom W).domain_nontrivial
local instance traceOriginGenericYReduced : _root_.IsReduced (YAffineRing W) := by
  apply (affine_isReduced_iff (CommRingCat.of (YAffineRing W))).mp
  exact isReduced_of_isOpenImmersion (inputYChartInclusion W)

def traceOriginGenericEvaluation : OriginNeighborhoodRing W s →+*
    (projectiveScheme W).functionField :=
  genericAffineOpenEvaluation (originNeighborhoodInclusion W s)

def traceOriginYRestriction : YAffineRing W →+* OriginNeighborhoodRing W s :=
  (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)).comp (originParameterMap W)

theorem traceOriginGenericEvaluation_restrict :
    (traceOriginGenericEvaluation W s).comp (traceOriginYRestriction W s) =
      nativeGenericYEvaluation W := by
  apply genericAffineOpenEvaluation_comp (inputYChartInclusion W)
    (originNeighborhoodInclusion W s) (traceOriginYRestriction W s)
  simp only [traceOriginYRestriction, CommRingCat.ofHom_comp, Spec.map_comp,
    originNeighborhoodInclusion, originParameterInclusion, inputYChartInclusion,
    Category.assoc]

theorem traceOriginGenericEvaluation_coordinates :
    nativeGenericAffineEvaluation W (affineX W) *
        (traceOriginGenericEvaluation W s (traceOriginNeighborhoodU W s))^2 =
      traceOriginGenericEvaluation W s (traceOriginNeighborhoodD W s) ∧
    nativeGenericAffineEvaluation W (affineY W) *
        (traceOriginGenericEvaluation W s (traceOriginNeighborhoodU W s))^3 =
      traceOriginGenericEvaluation W s (traceOriginNeighborhoodD W s) := by
  let E := traceOriginGenericEvaluation W s
  let u := E (traceOriginNeighborhoodU W s)
  let v := E (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) (originParameterV W))
  let D := E (traceOriginNeighborhoodD W s)
  have huR : u = nativeGenericYEvaluation W (affineU W) :=
    RingHom.congr_fun (traceOriginGenericEvaluation_restrict W s) (affineU W)
  have hvR : v = nativeGenericYEvaluation W (affineV W) :=
    RingHom.congr_fun (traceOriginGenericEvaluation_restrict W s) (affineV W)
  have hxy := nativeGenericChart_coordinates W
  have hxv : nativeGenericAffineEvaluation W (affineX W) * v = u := by
    rw [huR,hvR]; exact hxy.1
  have hyv : nativeGenericAffineEvaluation W (affineY W) * v = 1 := by
    rw [hvR]; exact hxy.2
  have hvD : v * D = u^3 := by
    have h := congrArg
      (E.comp (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)))
      (originParameterV_mul_D W)
    simpa only [RingHom.comp_apply, map_mul, map_pow] using! h
  have hD : D ≠ 0 :=
    ((originParameterD_isUnit W).map
      (E.comp (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)))).ne_zero
  have hv : v ≠ 0 := by intro h; rw [h,mul_zero] at hyv; exact zero_ne_one hyv
  have hu : u ≠ 0 := by
    intro h
    have h0 : v*D = 0 := by simpa only [h,zero_pow (by decide : (3:ℕ) ≠ 0)] using! hvD
    exact (mul_ne_zero hv hD) h0
  change nativeGenericAffineEvaluation W (affineX W)*u^2=D ∧
    nativeGenericAffineEvaluation W (affineY W)*u^3=D
  constructor
  · apply mul_right_cancel₀ hu
    calc
      (nativeGenericAffineEvaluation W (affineX W)*u^2)*u =
          nativeGenericAffineEvaluation W (affineX W)*(v*D) := by rw [hvD]; ring
      _ = (nativeGenericAffineEvaluation W (affineX W)*v)*D := by ring
      _ = D*u := by rw [hxv]; ring
  · calc
      nativeGenericAffineEvaluation W (affineY W)*u^3 =
          (nativeGenericAffineEvaluation W (affineY W)*v)*D := by rw [← hvD]; ring
      _ = D := by rw [hyv,one_mul]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceOriginGenericEvaluation_restrict
#print axioms VasiuICM.WeierstrassCubic.traceOriginGenericEvaluation_coordinates

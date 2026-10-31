import RequestProject.Vasiu.NativeCubicFiniteTranslationTrace
import RequestProject.Vasiu.NativeGroupTranslationComposition

/-! The zero summand is exactly the original affine x,y rational function,
not merely an analytically equal replacement. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable {K : Type u} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance traceZeroSourceIntegral : IsIntegral (projectiveScheme W) := projectiveScheme_isIntegral W
local instance traceZeroCoordinateDomain : IsDomain (AffineCoordinateRing W) :=
  inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
local instance traceZeroCoordinateReduced : _root_.IsReduced (AffineCoordinateRing W) := by
  apply (affine_isReduced_iff (CommRingCat.of (AffineCoordinateRing W))).mp
  exact isReduced_of_isOpenImmersion (affineChartInclusion W)

theorem affinePointTranslationIso_zero_hom :
    (affinePointTranslationIso W 0).hom = 𝟙 (projectiveScheme W) := by
  let G := projectiveCommGroupScheme W
  let psec : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom := affinePointToSection W 0
  have hp : schemeHomOverToOverHom psec =
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.overObj) := by
    change schemeHomOverToOverHom (affinePointToSection W 0) = _
    rw [affinePointToSection_zero_eq]
    exact schemeHomOverToOverHom_overHomToSchemeHomOver _
  change ((GrpObj.mulRight (schemeHomOverToOverHom psec)).hom).left = _
  rw [hp]
  exact congrArg (fun f : G.overObj ⟶ G.overObj => f.left)
    (native_mulRight_hom_one (G := G.overObj))

theorem translatedAffineEvaluation_zero :
    translatedAffineEvaluation W 0 = nativeGenericAffineEvaluation W := by
  have hh : CommRingCat.ofHom (translatedAffineEvaluation W 0) =
      CommRingCat.ofHom (nativeGenericAffineEvaluation W) := by
    apply Spec.map_injective
    apply (cancel_mono (affineChartInclusion W)).mp
    rw [translatedAffineEvaluation_spec, affinePointTranslationIso_zero_hom, Category.comp_id]
    change nativeTraceGenericPointMap W =
      Spec.map (CommRingCat.ofHom (genericAffineOpenEvaluation (affineChartInclusion W))) ≫
        affineChartInclusion W
    rw [genericAffineOpenEvaluation_spec, genericPointLiftToNonemptyOpen_fac]
    rfl
  exact congrArg CommRingCat.Hom.hom hh

@[simp] theorem translatedAffineX_zero :
    translatedAffineX W 0 = nativeGenericAffineEvaluation W (affineX W) :=
  RingHom.congr_fun (translatedAffineEvaluation_zero W) (affineX W)
@[simp] theorem translatedAffineY_zero :
    translatedAffineY W 0 = nativeGenericAffineEvaluation W (affineY W) :=
  RingHom.congr_fun (translatedAffineEvaluation_zero W) (affineY W)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.affinePointTranslationIso_zero_hom
#print axioms VasiuICM.WeierstrassCubic.translatedAffineEvaluation_zero

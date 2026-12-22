import RequestProject.Vasiu.NativeCubicPuncturedAffineChart
import RequestProject.Vasiu.GenericAffineOpenEvaluationRestriction
import RequestProject.Vasiu.NativeCubicChartPointOverlapReadback
import RequestProject.Vasiu.WeierstrassCubicBothInfinityChart

/-! The literal native Z/Y generic evaluations and their coordinate relations.
No embedding of either coordinate ring into an unrelated field is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart RationalExtension
variable {K : Type u} [Field K] (W : WeierstrassCurve K)

local instance : IsIntegral (projectiveScheme W) := projectiveScheme_isIntegral W
local instance : IsDomain (AffineCoordinateRing W) :=
  inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
local instance : Nontrivial (YAffineRing W) := (yOriginRingHom W).domain_nontrivial

local instance : _root_.IsReduced (AffineCoordinateRing W) := by
  apply (affine_isReduced_iff (CommRingCat.of (AffineCoordinateRing W))).mp
  exact isReduced_of_isOpenImmersion (affineChartInclusion W)
local instance : _root_.IsReduced (YAffineRing W) := by
  apply (affine_isReduced_iff (CommRingCat.of (YAffineRing W))).mp
  exact isReduced_of_isOpenImmersion (inputYChartInclusion W)

/-- Actual pullback of functions along the native generic lift to Z ≠ 0. -/
def nativeGenericAffineEvaluation :
    AffineCoordinateRing W →+* (projectiveScheme W).functionField :=
  genericAffineOpenEvaluation (affineChartInclusion W)

/-- Actual pullback of functions along the native generic lift to Y ≠ 0. -/
def nativeGenericYEvaluation :
    YAffineRing W →+* (projectiveScheme W).functionField :=
  genericAffineOpenEvaluation (inputYChartInclusion W)

theorem nativeGenericAffineEvaluation_injective :
    Function.Injective (nativeGenericAffineEvaluation W) :=
  genericAffineOpenEvaluation_injective (affineChartInclusion W)

theorem nativeAffineY_ne_zero : affineY W ≠ 0 := by
  simpa only [WeierstrassCurve.Affine.CoordinateRing.YClass, map_zero, sub_zero] using!
    (WeierstrassCurve.Affine.CoordinateRing.YClass_ne_zero (W' := W.toAffine)
      (0 : Polynomial K))

theorem nativeGenericChart_coordinates :
    nativeGenericAffineEvaluation W (affineX W) *
        nativeGenericYEvaluation W (affineV W) =
      nativeGenericYEvaluation W (affineU W) ∧
    nativeGenericAffineEvaluation W (affineY W) *
        nativeGenericYEvaluation W (affineV W) = 1 := by
  apply affineYChart_coordinates_of_spec_eq W
  · apply isUnit_iff_ne_zero.mpr
    intro h
    apply nativeAffineY_ne_zero W
    apply nativeGenericAffineEvaluation_injective W
    simpa only [map_zero] using! h
  · change Spec.map (CommRingCat.ofHom
        (genericAffineOpenEvaluation (affineChartInclusion W))) ≫ _ =
      Spec.map (CommRingCat.ofHom
        (genericAffineOpenEvaluation (inputYChartInclusion W))) ≫ _
    rw [genericAffineOpenEvaluation_spec, genericAffineOpenEvaluation_spec,
      genericPointLiftToNonemptyOpen_fac, genericPointLiftToNonemptyOpen_fac]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeGenericAffineEvaluation_injective
#print axioms VasiuICM.WeierstrassCubic.nativeAffineY_ne_zero
#print axioms VasiuICM.WeierstrassCubic.nativeGenericChart_coordinates

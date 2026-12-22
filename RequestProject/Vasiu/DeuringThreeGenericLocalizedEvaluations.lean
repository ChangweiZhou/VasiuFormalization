import RequestProject.Vasiu.DeuringThreeGlobalGenericExtension
import RequestProject.Vasiu.DeuringThreeLocalizedOriginReadback
import RequestProject.Vasiu.NativeCubicGenericChartCoordinates
import RequestProject.Vasiu.GenericAffineOpenEvaluationBase

/-! Native generic evaluations on the two actual Deuring source neighborhoods,
with literal restrictions to the original affine coordinate rings. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart RationalExtension
variable {K : Type u} [Field K] (a b : K)
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : IsDomain (AffineCoordinateRing (sourceCurve a b)) :=
  inferInstanceAs (IsDomain (sourceCurve a b).toAffine.CoordinateRing)
local instance : Nontrivial (LocalizedSource a b) :=
  nativeAffineXLocalization_nontrivial (sourceCurve a b)
local instance : Nontrivial (LocalizedOrigin a b) := (originEvaluation a b).domain_nontrivial
local instance : Nontrivial (YAffineRing (sourceCurve a b)) :=
  (yOriginRingHom (sourceCurve a b)).domain_nontrivial
local instance : IsOpenImmersion (originNeighborhoodInclusion a b) := by
  unfold originNeighborhoodInclusion originLocalizationMap
  infer_instance
local instance : _root_.IsReduced (AffineCoordinateRing (sourceCurve a b)) := by
  apply (affine_isReduced_iff (CommRingCat.of (AffineCoordinateRing (sourceCurve a b)))).mp
  exact isReduced_of_isOpenImmersion (affineChartInclusion (sourceCurve a b))
local instance : _root_.IsReduced (YAffineRing (sourceCurve a b)) := by
  apply (affine_isReduced_iff (CommRingCat.of (YAffineRing (sourceCurve a b)))).mp
  exact isReduced_of_isOpenImmersion (inputYChartInclusion (sourceCurve a b))
local instance : _root_.IsReduced (LocalizedSource a b) := by
  apply (affine_isReduced_iff (CommRingCat.of (LocalizedSource a b))).mp
  exact isReduced_of_isOpenImmersion (nativePuncturedAffineChart (sourceCurve a b))
local instance : _root_.IsReduced (LocalizedOrigin a b) := by
  apply (affine_isReduced_iff (CommRingCat.of (LocalizedOrigin a b))).mp
  exact isReduced_of_isOpenImmersion (originNeighborhoodInclusion a b)

def genericLocalizedAffineEvaluation : LocalizedSource a b →+*
    (projectiveScheme (sourceCurve a b)).functionField :=
  genericAffineOpenEvaluation (nativePuncturedAffineChart (sourceCurve a b))

def genericLocalizedOriginEvaluation : LocalizedOrigin a b →+*
    (projectiveScheme (sourceCurve a b)).functionField :=
  genericAffineOpenEvaluation (originNeighborhoodInclusion a b)

theorem genericLocalizedAffineEvaluation_restrict :
    (genericLocalizedAffineEvaluation a b).comp (sourceLocalizationMap a b) =
      nativeGenericAffineEvaluation (sourceCurve a b) := by
  exact genericAffineOpenEvaluation_comp (affineChartInclusion (sourceCurve a b))
    (nativePuncturedAffineChart (sourceCurve a b)) (sourceLocalizationMap a b) rfl

theorem genericLocalizedOriginEvaluation_restrict :
    (genericLocalizedOriginEvaluation a b).comp (originLocalizationMap a b) =
      nativeGenericYEvaluation (sourceCurve a b) := by
  exact genericAffineOpenEvaluation_comp (inputYChartInclusion (sourceCurve a b))
    (originNeighborhoodInclusion a b) (originLocalizationMap a b) rfl

theorem genericLocalizedEvaluations_base (r : K) :
    genericLocalizedAffineEvaluation a b (localizedBase a b r) =
      genericLocalizedOriginEvaluation a b (originLocalizedBase a b r) := by
  have hz := congrArg (fun f : AffineCoordinateRing (sourceCurve a b) →+*
      (projectiveScheme (sourceCurve a b)).functionField =>
      f (algebraMap K (AffineCoordinateRing (sourceCurve a b)) r))
    (genericLocalizedAffineEvaluation_restrict a b)
  have hy := congrArg (fun f : YAffineRing (sourceCurve a b) →+*
      (projectiveScheme (sourceCurve a b)).functionField =>
      f ((algebraMap K (YAffineRing (sourceCurve a b)) : K →+* YAffineRing (sourceCurve a b)) r))
    (genericLocalizedOriginEvaluation_restrict a b)
  have hbase := genericAffineOpenEvaluation_base (structureMorphism (sourceCurve a b))
    (affineChartInclusion (sourceCurve a b)) (inputYChartInclusion (sourceCurve a b))
    (algebraMap K (AffineCoordinateRing (sourceCurve a b)))
    ((algebraMap K (YAffineRing (sourceCurve a b)) : K →+* YAffineRing (sourceCurve a b)))
    (affineChartInclusion_over (sourceCurve a b)) (inputYChartInclusion_over (sourceCurve a b))
  exact hz.trans ((congrArg (fun f => f r) hbase).trans hy.symm)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalizedAffineEvaluation_restrict
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalizedOriginEvaluation_restrict
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalizedEvaluations_base

import RequestProject.Vasiu.DeuringThreeGenericLocalizedEvaluations

/-! Exact Spec readbacks of the two native generic coordinate evaluations. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K)
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : Nontrivial (LocalizedSource a b) :=
  nativeAffineXLocalization_nontrivial (sourceCurve a b)
local instance : Nontrivial (LocalizedOrigin a b) := (originEvaluation a b).domain_nontrivial
local instance : Nonempty (originNeighborhood a b) := by
  unfold originNeighborhood
  infer_instance
local instance : IsOpenImmersion (originNeighborhoodInclusion a b) := by
  unfold originNeighborhoodInclusion originLocalizationMap
  infer_instance

theorem genericLocalizedAffineEvaluation_spec :
    Spec.map (CommRingCat.ofHom (genericLocalizedAffineEvaluation a b)) =
      genericPointLiftToNonemptyOpen (nativePuncturedAffineChart (sourceCurve a b)) :=
  Spec.map_preimage _

theorem genericLocalizedOriginEvaluation_spec :
    Spec.map (CommRingCat.ofHom (genericLocalizedOriginEvaluation a b)) =
      genericPointLiftToNonemptyOpen (originNeighborhoodInclusion a b) :=
  Spec.map_preimage _

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalizedAffineEvaluation_spec
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalizedOriginEvaluation_spec

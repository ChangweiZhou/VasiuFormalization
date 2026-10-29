import RequestProject.Vasiu.DeuringThreeGenericOriginAgreement
import RequestProject.Vasiu.GenericExtensionOpenReadback

/-! A genuine pointed global morphism from the actual Deuring rational map.
The origin equality follows from its regular local formula, not from a
supplied pointedness premise. Degree and kernel remain separate obligations. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

theorem exists_pointedGlobalExtension :
    letI := projectiveScheme_isIntegral (sourceCurve a b)
    ∃ g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b),
      g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b) ∧
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
          (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
        nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) ∧
      yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b) := by
  letI := projectiveScheme_isIntegral (sourceCurve a b)
  letI := target_isElliptic a b
  letI : Scheme.IsSeparated (projectiveScheme (targetCurve a b)) := by
    change Scheme.IsSeparated (Proj (degree (targetCurve a b)))
    infer_instance
  letI : Nontrivial (LocalizedOrigin a b) := (originEvaluation a b).domain_nontrivial
  letI : Nonempty (originNeighborhood a b) := by
    unfold originNeighborhood
    infer_instance
  letI : IsOpenImmersion (originNeighborhoodInclusion a b) := by
    unfold originNeighborhoodInclusion originLocalizationMap
    infer_instance
  obtain ⟨g, hover, hgeneric⟩ := exists_globalGenericExtension a b
  refine ⟨g, hover, hgeneric, ?_⟩
  exact global_extension_section_readback (originNeighborhoodInclusion a b)
    g (originNeighborhoodMap a b) (hgeneric.trans (genericOriginAgreement a b))
    (originNeighborhoodLift a b) (yOriginSection (sourceCurve a b))
    (yOriginSection (targetCurve a b))
    (originNeighborhoodLift_source a b) (originNeighborhoodLift_target a b)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.exists_pointedGlobalExtension

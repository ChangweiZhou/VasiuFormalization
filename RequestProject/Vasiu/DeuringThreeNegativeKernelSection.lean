import RequestProject.Vasiu.DeuringThreeNegativeKernelEvaluation
import RequestProject.Vasiu.NativeCubicAffineYChartComparison
import RequestProject.Vasiu.DeuringThreeGenericOriginAgreement

/-! The literal affine point (0,-b) factors through the actual regular
origin neighborhood, where the constructed map sends it to the target origin. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

theorem negativeKernel_affineEquation : (sourceCurve a b).toAffine.Equation 0 (-b) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [sourceCurve]
  ring

def negativeKernelAffineMap : AffineCoordinateRing (sourceCurve a b) →ₐ[K] K :=
  affineEquationAlgHom (sourceCurve a b) (negativeKernel_affineEquation a b)

def negativeKernelSection : Spec (CommRingCat.of K) ⟶ projectiveScheme (sourceCurve a b) :=
  affineAlgSection (sourceCurve a b) (negativeKernelAffineMap a b)

def negativeKernelLift : Spec (CommRingCat.of K) ⟶ originNeighborhood a b :=
  Spec.map (CommRingCat.ofHom (negativeKernelEvaluation a b))

theorem negativeKernelSection_yChart :
    negativeKernelSection a b =
      Spec.map (CommRingCat.ofHom (negativeKernelYEvaluation a b)) ≫
        inputYChartInclusion (sourceCurve a b) := by
  apply affineYChart_compare (sourceCurve a b) (negativeKernelAffineMap a b).toRingHom
    (negativeKernelYEvaluation a b)
  · intro r
    change negativeKernelAffineMap a b
      (algebraMap K (AffineCoordinateRing (sourceCurve a b)) r) = _
    rw [(negativeKernelAffineMap a b).commutes, negativeKernelYEvaluation_base]
    rfl
  · change affineEquationAlgHom (sourceCurve a b) (negativeKernel_affineEquation a b)
      (affineX (sourceCurve a b)) * _ = _
    rw [affineEquationAlgHom_X, negativeKernelYEvaluation_U, zero_mul]
  · change affineEquationAlgHom (sourceCurve a b) (negativeKernel_affineEquation a b)
      (affineY (sourceCurve a b)) * _ = _
    rw [affineEquationAlgHom_Y, negativeKernelYEvaluation_V, neg_mul_neg,
      mul_inv_cancel₀ (source_b_ne_zero a b)]

@[reassoc] theorem negativeKernelLift_source :
    negativeKernelLift a b ≫ originNeighborhoodInclusion a b = negativeKernelSection a b := by
  rw [negativeKernelSection_yChart]
  simp only [negativeKernelLift, originNeighborhoodInclusion, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (negativeKernelEvaluation_map a b)

@[reassoc] theorem negativeKernelLift_target :
    negativeKernelLift a b ≫ originNeighborhoodMap a b = yOriginSection (targetCurve a b) := by
  simp only [negativeKernelLift, originNeighborhoodMap, yOriginSection,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact negativeKernelEvaluation_target a b

theorem negativeKernelSection_image_of_genericExtension
    (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
    (hgeneric : letI := projectiveScheme_isIntegral (sourceCurve a b)
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
        (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b)) :
    negativeKernelSection a b ≫ g = yOriginSection (targetCurve a b) := by
  letI := projectiveScheme_isIntegral (sourceCurve a b)
  letI : Nontrivial (LocalizedOrigin a b) := (originEvaluation a b).domain_nontrivial
  letI : Nonempty (originNeighborhood a b) := by unfold originNeighborhood; infer_instance
  letI : IsOpenImmersion (originNeighborhoodInclusion a b) := by
    unfold originNeighborhoodInclusion originLocalizationMap
    infer_instance
  letI : Scheme.IsSeparated (projectiveScheme (targetCurve a b)) := by
    change Scheme.IsSeparated (Proj (degree (targetCurve a b)))
    infer_instance
  exact global_extension_section_readback (originNeighborhoodInclusion a b)
    g (originNeighborhoodMap a b) (hgeneric.trans (genericOriginAgreement a b))
    (negativeKernelLift a b) (negativeKernelSection a b)
    (yOriginSection (targetCurve a b))
    (negativeKernelLift_source a b) (negativeKernelLift_target a b)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernelSection_yChart
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernelLift_source
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernelLift_target
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernelSection_image_of_genericExtension

import RequestProject.Vasiu.DeuringThreeGlobalKernelTwoCharts
import RequestProject.Vasiu.DeuringThreeOriginKernelSplitScheme

/-! Literal O, -P and P components in the genuine kernel, read through the
actual two-chart splitting and native inversion. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

def globalKernelOriginSection : Spec (CommRingCat.of K) ⟶ GlobalKernel a b g :=
  coprod.inl ≫ (originKernelSplitSchemeIso a b).hom ≫ globalKernelOriginChart a b g hgeneric

def globalKernelNegativeSection : Spec (CommRingCat.of K) ⟶ GlobalKernel a b g :=
  coprod.inr ≫ (originKernelSplitSchemeIso a b).hom ≫ globalKernelOriginChart a b g hgeneric

def globalKernelPositiveSection : Spec (CommRingCat.of K) ⟶ GlobalKernel a b g :=
  globalKernelNegativeSection a b g hgeneric ≫ globalKernelNegation a b g hover hpoint

instance globalKernelOriginSection_isOpenImmersion :
    IsOpenImmersion (globalKernelOriginSection a b g hgeneric) := by
  unfold globalKernelOriginSection
  infer_instance
instance globalKernelNegativeSection_isOpenImmersion :
    IsOpenImmersion (globalKernelNegativeSection a b g hgeneric) := by
  unfold globalKernelNegativeSection
  infer_instance
instance globalKernelPositiveSection_isOpenImmersion :
    IsOpenImmersion (globalKernelPositiveSection a b g hover hpoint hgeneric) := by
  unfold globalKernelPositiveSection
  infer_instance

@[reassoc] theorem globalKernelOriginSection_fst :
    globalKernelOriginSection a b g hgeneric ≫ pullback.fst _ _ =
      yOriginSection (sourceCurve a b) := by
  simp only [globalKernelOriginSection, Category.assoc, globalKernelOriginChart_fst,
    originKernelSplitSchemeIso_inl_localization_assoc]
  exact originNeighborhoodLift_source a b

@[reassoc] theorem globalKernelNegativeSection_fst :
    globalKernelNegativeSection a b g hgeneric ≫ pullback.fst _ _ = negativeKernelSection a b := by
  simp only [globalKernelNegativeSection, Category.assoc, globalKernelOriginChart_fst,
    originKernelSplitSchemeIso_inr_localization_assoc]
  exact negativeKernelLift_source a b

@[reassoc] theorem globalKernelPositiveSection_fst :
    globalKernelPositiveSection a b g hover hpoint hgeneric ≫ pullback.fst _ _ =
      positiveKernelSection a b := by
  simp only [globalKernelPositiveSection, Category.assoc, globalKernelNegation_fst,
    globalKernelNegativeSection_fst_assoc, negativeKernelSection_negation]

@[reassoc] theorem globalKernelOriginSection_snd :
    globalKernelOriginSection a b g hgeneric ≫ pullback.snd _ _ = 𝟙 _ := by
  simp only [globalKernelOriginSection, Category.assoc, globalKernelOriginChart_snd,
    originKernelSplitSchemeIso_inl_assoc]
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (originKernelEvaluation_base a b)

@[reassoc] theorem globalKernelNegativeSection_snd :
    globalKernelNegativeSection a b g hgeneric ≫ pullback.snd _ _ = 𝟙 _ := by
  simp only [globalKernelNegativeSection, Category.assoc, globalKernelOriginChart_snd,
    originKernelSplitSchemeIso_inr_assoc]
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (negativeOriginKernelEvaluation_base a b)

@[reassoc] theorem globalKernelPositiveSection_snd :
    globalKernelPositiveSection a b g hover hpoint hgeneric ≫ pullback.snd _ _ = 𝟙 _ := by
  simp only [globalKernelPositiveSection, Category.assoc, globalKernelNegation_snd,
    globalKernelNegativeSection_snd]

@[reassoc] theorem globalKernelOriginSection_negation :
    globalKernelOriginSection a b g hgeneric ≫ globalKernelNegation a b g hover hpoint =
      globalKernelOriginSection a b g hgeneric := by
  apply pullback.hom_ext
  · simp only [Category.assoc, globalKernelNegation_fst,
      globalKernelOriginSection_fst_assoc, globalKernelOriginSection_fst,
      projectiveNegation_origin]
  · simp only [Category.assoc, globalKernelNegation_snd]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelOriginSection_fst
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelNegativeSection_fst
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelPositiveSection_fst
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelOriginSection_negation

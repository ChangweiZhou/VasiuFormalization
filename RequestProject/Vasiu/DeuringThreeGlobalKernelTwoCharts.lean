import RequestProject.Vasiu.DeuringThreeGlobalKernelOriginChart
import RequestProject.Vasiu.DeuringThreeGlobalKernelNegation

/-! Two actual copies of the split local kernel cover the global kernel.
The second chart is obtained by native inversion, with the same global map. -/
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

def globalKernelInverseOriginChart : Spec (CommRingCat.of (OriginKernelQuotient a b)) ⟶
    GlobalKernel a b g :=
  globalKernelOriginChart a b g hgeneric ≫ globalKernelNegation a b g hover hpoint

instance globalKernelInverseOriginChart_isOpenImmersion :
    IsOpenImmersion (globalKernelInverseOriginChart a b g hover hpoint hgeneric) := by
  unfold globalKernelInverseOriginChart
  infer_instance

@[reassoc] theorem globalKernelInverseOriginChart_fst :
    globalKernelInverseOriginChart a b g hover hpoint hgeneric ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (originKernelQuotientMap a b)) ≫
        inverseOriginNeighborhoodInclusion a b := by
  simp only [globalKernelInverseOriginChart, Category.assoc, globalKernelNegation_fst,
    globalKernelOriginChart_fst_assoc, inverseOriginNeighborhoodInclusion]

@[reassoc] theorem globalKernelInverseOriginChart_snd :
    globalKernelInverseOriginChart a b g hover hpoint hgeneric ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (originKernelBase a b)) := by
  simp only [globalKernelInverseOriginChart, Category.assoc, globalKernelNegation_snd,
    globalKernelOriginChart_snd]

theorem globalKernelInverseOriginChart_opensRange :
    (globalKernelInverseOriginChart a b g hover hpoint hgeneric).opensRange =
      pullback.fst g (yOriginSection (targetCurve a b)) ⁻¹ᵁ
        (inverseOriginNeighborhoodInclusion a b).opensRange := by
  have hinv (p : GlobalKernel a b g) :
      globalKernelNegation a b g hover hpoint (globalKernelNegation a b g hover hpoint p) = p := by
    change (globalKernelNegation a b g hover hpoint ≫
      globalKernelNegation a b g hover hpoint) p = p
    rw [globalKernelNegation_involutive]
    rfl
  have hr : (globalKernelInverseOriginChart a b g hover hpoint hgeneric).opensRange =
      globalKernelNegation a b g hover hpoint ⁻¹ᵁ
        (globalKernelOriginChart a b g hgeneric).opensRange := by
    apply TopologicalSpace.Opens.ext
    ext p
    constructor
    · intro hp
      obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
      apply Scheme.Hom.mem_opensRange.mpr
      refine ⟨q, ?_⟩
      change globalKernelOriginChart a b g hgeneric q =
        globalKernelNegation a b g hover hpoint
          (globalKernelNegation a b g hover hpoint (globalKernelOriginChart a b g hgeneric q))
      exact (hinv _).symm
    · intro hp
      obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
      apply Scheme.Hom.mem_opensRange.mpr
      refine ⟨q, ?_⟩
      change globalKernelNegation a b g hover hpoint (globalKernelOriginChart a b g hgeneric q) = p
      rw [hq, hinv]
  rw [hr, globalKernelOriginChart_opensRange,
    ← Scheme.Hom.comp_preimage, globalKernelNegation_fst,
    Scheme.Hom.comp_preimage, inverseOriginNeighborhoodInclusion_opensRange]

theorem globalKernel_actualTwoCharts_cover :
    (globalKernelOriginChart a b g hgeneric).opensRange ⊔
      (globalKernelInverseOriginChart a b g hover hpoint hgeneric).opensRange = ⊤ := by
  rw [globalKernelOriginChart_opensRange, globalKernelInverseOriginChart_opensRange]
  exact globalKernel_twoOpenCover a b g hgeneric

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelInverseOriginChart_fst
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelInverseOriginChart_opensRange
#print axioms VasiuICM.DeuringThreeCandidate.globalKernel_actualTwoCharts_cover

import RequestProject.Vasiu.DeuringThreeGlobalKernelComponentsIso
import RequestProject.Vasiu.DeuringThreeKernelSectionTripling
import RequestProject.Vasiu.CyclicKernelTorsionPreimage

/-! The whole actual scheme-theoretic kernel is killed by three. The proof
uses its actual labeled coproduct isomorphism and native section tripling. -/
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

include hover hpoint hgeneric in
theorem globalKernel_inclusion_mulByThree :
    pullback.fst g (yOriginSection (targetCurve a b)) ≫
        (projectiveCommGroupScheme (sourceCurve a b)).mulByN 3 =
      pullback.snd g (yOriginSection (targetCurve a b)) ≫
        yOriginSection (sourceCurve a b) := by
  apply (cancel_epi (globalKernelComponentsIso a b g hover hpoint hgeneric).hom).mp
  apply Sigma.hom_ext
  intro i
  simp only [Category.assoc, globalKernelComponentsIso_component_assoc]
  fin_cases i
  · change globalKernelOriginSection a b g hgeneric ≫ _ ≫ _ =
      globalKernelOriginSection a b g hgeneric ≫ _ ≫ _
    rw [globalKernelOriginSection_fst_assoc, globalKernelOriginSection_snd_assoc]
    exact (projectiveCommGroupScheme (sourceCurve a b)).one_comp_mulByN 3
  · change globalKernelNegativeSection a b g hgeneric ≫ _ ≫ _ =
      globalKernelNegativeSection a b g hgeneric ≫ _ ≫ _
    rw [globalKernelNegativeSection_fst_assoc, globalKernelNegativeSection_snd_assoc, negativeKernelSection_mulByThree]
  · change globalKernelPositiveSection a b g hover hpoint hgeneric ≫ _ ≫ _ =
      globalKernelPositiveSection a b g hover hpoint hgeneric ≫ _ ≫ _
    rw [globalKernelPositiveSection_fst_assoc, globalKernelPositiveSection_snd_assoc, positiveKernelSection_mulByThree]

#print axioms globalKernel_inclusion_mulByThree
end VasiuICM.DeuringThreeCandidate

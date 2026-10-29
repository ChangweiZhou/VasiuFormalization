import RequestProject.Vasiu.DeuringThreeGlobalKernelBasisLabels
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabels

/-! The produced lower-first alignment discharges the actual kernel condition
for the same native group morphism. No kernel-inclusion hypothesis is added. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

include hpoint hgeneric in
theorem normalizedFirst_kernel (N : ℕ)
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hA : ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N A).val = positiveKernelSection a b) :
    ((schemeHomOverToOverHom A)^N) ≫
      (Over.homMk g hover : (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
        (projectiveCommGroupScheme (targetCurve a b)).overObj) = 1 := by
  rw [← (projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw_nsmul]
  apply Over.OverMorphism.ext
  change ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) N A).val ≫ g = yOriginSection (targetCurve a b)
  rw [hA]
  exact positiveKernelSection_image_of_pointed_genericExtension a b g hover hpoint hgeneric

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.normalizedFirst_kernel

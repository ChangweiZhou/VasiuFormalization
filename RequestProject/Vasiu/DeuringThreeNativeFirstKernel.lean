import RequestProject.Vasiu.DeuringThreeNativeGroupKernelBridge

/-! Explicit represented-Hom types isolate the first-generator kernel law
from native source/target group instance inference. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K]
local instance : CommRing K := Field.toCommRing
variable (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) := projectiveScheme_isIntegral _
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b) (canonicalLocalizedAffineMap a b))

include hpoint hgeneric in
theorem nativeDeuringGroupMap_firstKernel (N : ℕ)
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hA : ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N A).val = positiveKernelSection a b) :
    (((schemeHomOverToOverHom A)^N) : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
        (projectiveCommGroupScheme (sourceCurve a b)).overObj) ≫
      nativeDeuringGroupMap a b g hover =
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
        (projectiveCommGroupScheme (targetCurve a b)).overObj) := by
  apply Over.OverMorphism.ext
  change (((schemeHomOverToOverHom A)^N).left) ≫ g = yOriginSection (targetCurve a b)
  rw [← (projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw_nsmul]
  change ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) N A).val ≫ g = yOriginSection (targetCurve a b)
  rw [hA]
  exact positiveKernelSection_image_of_pointed_genericExtension a b g hover hpoint hgeneric

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.nativeDeuringGroupMap_firstKernel

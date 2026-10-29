import RequestProject.Vasiu.CyclicThreeQuotientDrinfeldBasis
import RequestProject.Vasiu.DeuringThreeGlobalKernelKilledThree
import RequestProject.Vasiu.DeuringThreeGlobalKernelBasisLabels
import RequestProject.Vasiu.DeuringThreeNormalizedFirstKernel
import RequestProject.Vasiu.DeuringThreeNativeGroupGeometry
import RequestProject.Vasiu.DeuringThreeNativeGroupKernelBridge
import RequestProject.Vasiu.DeuringThreeNativeFirstKernel

/-! Same-map native application. All geometric instances and carrier/kernel
conversions are supplied by the separately checked opaque native helpers.
The original existential producer discharges the explicit map properties. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K]
local instance : CommRing K := Field.toCommRing
variable (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b

theorem normalized_threePower_target_basis_of_globalMap
    (h3 : IsUnit (3 : K)) (n : ℕ)
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hb : (projectiveCommGroupScheme (sourceCurve a b)).IsDrinfeldBasisOver (3*3^n) (𝟙 _) A B)
    (hA : ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (3^n) A).val = positiveKernelSection a b)
    (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
    (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
    (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
    (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
        (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b) (canonicalLocalizedAffineMap a b))
    (hgroup : IsMonHom (Over.homMk g hover :
      (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
        (projectiveCommGroupScheme (targetCurve a b)).overObj))
    (hmul : (projectiveCommGroupScheme (sourceCurve a b)).mulByN (3^n) ≫ g =
      g ≫ (projectiveCommGroupScheme (targetCurve a b)).mulByN (3^n))
    (hsurj : Surjective g) :
    ∃ C D : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
        (projectiveCommGroupScheme (targetCurve a b)).hom,
      (projectiveCommGroupScheme (targetCurve a b)).IsDrinfeldBasisOver (3^n) (𝟙 _) C D := by
  letI : IsSeparated (projectiveCommGroupScheme (sourceCurve a b)).hom := nativeSourceGroup_separated a b
  letI : IsSeparated (projectiveCommGroupScheme (targetCurve a b)).hom := nativeTargetGroup_separated a b
  letI : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme (sourceCurve a b)).hom := nativeSourceGroup_smoothRelativeOne a b
  letI : Etale ((projectiveCommGroupScheme (sourceCurve a b)).torsion (3*3^n)).hom := nativeSourceGroup_upperTorsion_etale a b h3 n
  letI : Etale ((projectiveCommGroupScheme (targetCurve a b)).torsion (3^n)).hom := nativeTargetGroup_lowerTorsion_etale a b h3 n
  letI : IsMonHom (nativeDeuringGroupMap a b g hover) := hgroup
  letI : Surjective (nativeDeuringGroupMap a b g hover).left := hsurj
  have hkill := nativeDeuringGroupKernel_killedThree a b g hover hpoint hgeneric
  have he := nativeDeuringGroupKernel_basisLabels a b g hover hpoint hgeneric (3^n) A B hb hA
  refine ⟨(projectiveCommGroupScheme (sourceCurve a b)).cyclicImageFirst (projectiveCommGroupScheme (targetCurve a b)) (nativeDeuringGroupMap a b g hover) A,
    (projectiveCommGroupScheme (sourceCurve a b)).cyclicImageSecond (projectiveCommGroupScheme (targetCurve a b)) (nativeDeuringGroupMap a b g hover) B,
    ?_⟩
  refine (projectiveCommGroupScheme (sourceCurve a b)).cyclicQuotient_isDrinfeldBasis
    (projectiveCommGroupScheme (targetCurve a b)) (3^n) (nativeDeuringGroupMap a b g hover)
    hmul hkill A B hb ?_ (nativeDeuringGroupKernelIso a b g hover hpoint hgeneric) he
  apply Over.OverMorphism.ext
  change (((schemeHomOverToOverHom A)^(3^n)).left) ≫ g = yOriginSection (targetCurve a b)
  rw [← (projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw_nsmul]
  change ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) (3^n) A).val ≫ g = yOriginSection (targetCurve a b)
  rw [hA]
  exact positiveKernelSection_image_of_pointed_genericExtension a b g hover hpoint hgeneric

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.normalized_threePower_target_basis_of_globalMap

import RequestProject.Vasiu.NativeCyclicNormalizedTargetBasisNoetherian
import RequestProject.Vasiu.NativeCubicCyclicQuotientNoetherianAbelianScheme
import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass

/-! The actual Noetherian cyclic target with its produced full-three marking.
The normalized source upper basis and its kernel alignment remain explicit;
no target model, full-three basis, torsion étaleness, or smoothness is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hd : 2 ≤ d)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*3) (𝟙 _) A B)
variable (hAP : (schemeHomOverToOverHom A)^3 = schemeHomOverToOverHom P)
variable (h3 : IsUnit (3 : R))

def nativeCyclicNormalizedThreeMarkedFamily : OriginalMarkedFamily R where
  family := nativeCyclicQuotientAbelianSchemeNoetherian W d hu P Q hd hb
  relativeDimension := nativeCyclicQuotientAbelianSchemeNoetherian_relativeDimension W d hu P Q hd hb
  first := (projectiveCommGroupScheme W).cyclicImageFirst
    (nativeCyclicQuotientCommGroup W d hu P Q hd hb)
    (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom A
  second := (projectiveCommGroupScheme W).cyclicDegreeImageSecond
    (nativeCyclicQuotientCommGroup W d hu P Q hd hb) d
    (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom B
  basis := nativeCyclicNormalizedTarget_isDrinfeldBasis_noetherian
    W d hu P Q hd hb 3 A B hupper hAP
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using! hu.mul h3)
  three_isUnit := h3

@[simp] theorem nativeCyclicNormalizedThreeMarkedFamily_group :
    (nativeCyclicNormalizedThreeMarkedFamily W d hu P Q hd hb A B hupper hAP h3).family.toCommGroupSchemeOver =
      nativeCyclicQuotientCommGroup W d hu P Q hd hb := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedThreeMarkedFamily

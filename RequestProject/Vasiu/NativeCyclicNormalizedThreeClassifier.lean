import RequestProject.Vasiu.NativeCyclicNormalizedThreeMarkedFamily
import RequestProject.Vasiu.OriginalMarkedClassifierPointedIso

/-! The actual cyclic target produces its coefficient map over the ORIGINAL
ground and a pointed marked comparison to the universal pullback. This new map
is not identified with the previous coefficient map; no native target equation
is an input. Normalization of the source upper basis remains explicit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [Algebra R0 R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hd : 2 ≤ d)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*3) (𝟙 _) A B)
variable (hAP : (schemeHomOverToOverHom A)^3 = schemeHomOverToOverHom P)
variable (h3 : IsUnit (3 : R))

def nativeCyclicNormalizedThreeCoefficientMap : VasiuICM.StandardModularIntegralLevelThree.CoordinateRing R0 →ₐ[R0] R :=
  OriginalMarkedFamily.classifierAlgHom R0
    (nativeCyclicNormalizedThreeMarkedFamily W d hu P Q hd hb A B hupper hAP h3)

theorem nativeCyclicNormalizedThreeCoefficientMap_markedIso :
    let M := nativeCyclicNormalizedThreeMarkedFamily W d hu P Q hd hb A B hupper hAP h3
    let φ := nativeCyclicNormalizedThreeCoefficientMap R0 W d hu P Q hd hb A B hupper hAP h3
    ∃ e : M.family.carrier ≅ (universalMarkedPullbackObject R0 φ).carrier,
      OriginalMarkedCarrierComparison M.family (universalMarkedPullbackObject R0 φ)
        M.first M.second (universalMarkedPullbackFirst R0 φ)
        (universalMarkedPullbackSecond R0 φ) e := by
  let M := nativeCyclicNormalizedThreeMarkedFamily W d hu P Q hd hb A B hupper hAP h3
  exact ⟨OriginalMarkedFamily.classifierPullbackIso R0 M,
    OriginalMarkedFamily.classifierPullbackIso_spec R0 M⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedThreeCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedThreeCoefficientMap_markedIso

import RequestProject.Vasiu.RationalDeckUniversalProjectiveSwap
import RequestProject.Vasiu.UniversalMarkedPullbackNativeIso
import RequestProject.Vasiu.OriginalMarkedSwapBaseChange

/-! The checked rational S-swap is an actual pointed, ordered-marked
comparison of original abelian families, not a transported group operation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularDeckInvolution
  StandardModularDeckMarkedSwap WeierstrassCubic

abbrev rationalNativeFamily : OriginalMarkedFamily StandardModularFineLevelThreeScheme.CoordinateRing :=
  universalNativeFamily ℚ

abbrev rationalSigmaPullbackFamily : OriginalMarkedFamily StandardModularFineLevelThreeScheme.CoordinateRing :=
  universalPullbackFamily ℚ sigmaAlg

def rationalDeckOriginalCarrierIso : rationalSigmaPullbackFamily.family.carrier ≅
    rationalNativeFamily.swap.family.carrier :=
  universalMarkedPullbackNativeIso ℚ sigmaAlg ≪≫ universalProjectiveSwapIso

theorem rationalDeckOriginalCarrierComparison :
    AbelianSchemeCore.OriginalMarkedCarrierComparison
      rationalSigmaPullbackFamily.family rationalNativeFamily.swap.family
      rationalSigmaPullbackFamily.first rationalSigmaPullbackFamily.second
      rationalNativeFamily.swap.first rationalNativeFamily.swap.second
      rationalDeckOriginalCarrierIso := by
  refine ⟨?_,?_,?_,?_⟩
  · change ((universalMarkedPullbackNativeIso ℚ sigmaAlg).hom ≫
      universalProjectiveSwapIso.hom) ≫ structureMorphism rationalUniversalPresentation.curve = _
    rw [Category.assoc,universalProjectiveSwapIso_over]
    exact universalMarkedPullbackNativeIso_over ℚ sigmaAlg
  · change (universalMarkedPullbackObject ℚ sigmaAlg).one ≫
      ((universalMarkedPullbackNativeIso ℚ sigmaAlg).hom ≫ universalProjectiveSwapIso.hom) =
        yOriginSection rationalUniversalPresentation.curve
    rw [← Category.assoc,universalMarkedPullbackNativeIso_origin]
    exact universalProjectiveSwapIso_origin
  · change (universalMarkedPullbackFirst ℚ sigmaAlg).val ≫
      ((universalMarkedPullbackNativeIso ℚ sigmaAlg).hom ≫ universalProjectiveSwapIso.hom) =
        (universalNativeFamily ℚ).second.val
    rw [universalNativeFamily_second,← Category.assoc,
      universalMarkedPullbackNativeIso_first]
    exact universalProjectiveSwapIso_first
  · change (universalMarkedPullbackSecond ℚ sigmaAlg).val ≫
      ((universalMarkedPullbackNativeIso ℚ sigmaAlg).hom ≫ universalProjectiveSwapIso.hom) =
        (universalNativeFamily ℚ).first.val
    rw [universalNativeFamily_first,← Category.assoc,
      universalMarkedPullbackNativeIso_second]
    exact universalProjectiveSwapIso_second

theorem rationalDeckOriginal_isIsomorphic :
    IsIsomorphic rationalSigmaPullbackFamily rationalNativeFamily.swap :=
  ⟨rationalDeckOriginalCarrierIso,rationalDeckOriginalCarrierComparison⟩

theorem classifierAlgHom_rationalNative_swap :
    classifierAlgHom ℚ rationalNativeFamily.swap = sigmaAlg := by
  have h := (classifierAlgHom_eq_iff ℚ rationalSigmaPullbackFamily rationalNativeFamily.swap).2
    rationalDeckOriginal_isIsomorphic
  exact h.symm.trans (classifierAlgHom_universalPullback ℚ sigmaAlg)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.rationalDeckOriginal_isIsomorphic
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_rationalNative_swap

import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass
import RequestProject.Vasiu.UniversalAbelianRelativeDimension
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis

/-! The prescribed native universal abelian scheme itself as an original
marked family, retaining its independent group law and full graph-ideal basis. -/
noncomputable section
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

def universalNativeFamily (R : Type) [CommRing R] : OriginalMarkedFamily (CoordinateRing R) where
  family := universalAbelianScheme R
  relativeDimension := inferInstance
  first := universalIntrinsicFirst R
  second := universalIntrinsicSecond R
  basis := universalIntrinsic_isDrinfeldBasis R
  three_isUnit := coordinateThree_isUnit R

@[simp] theorem universalNativeFamily_first (R : Type) [CommRing R] :
    (universalNativeFamily R).first.val = (universalMarkedPresentation R).firstSection :=
  universalIntrinsicFirst_val R

@[simp] theorem universalNativeFamily_second (R : Type) [CommRing R] :
    (universalNativeFamily R).second.val = (universalMarkedPresentation R).secondSection :=
  universalIntrinsicSecond_val R

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.universalNativeFamily

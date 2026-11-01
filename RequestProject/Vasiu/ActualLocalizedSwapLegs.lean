import RequestProject.Vasiu.ActualLocalizedSwapEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSwapLegs_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSwapLegs_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedStageSwap_left (j : Under i) :
    (actualLocalizedStageSwapEquiv R i s t j).toRingHom.comp (actualLocalizedStageProductLeft R i s t j) =
      actualLocalizedStageProductRight R i t s j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
  apply RingHom.ext
  intro x
  change (actualLocalizedStageSwapEquiv R i s t j) (actualLocalizedStageProductLeft R i s t j (algebraMap _ _ x)) =
    actualLocalizedStageProductRight R i t s j (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedStageSwapEquiv_numerator, actualLocalizedStageSwapEquiv_symm_numerator,
    actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator]

theorem actualLocalizedStageSwap_right (j : Under i) :
    (actualLocalizedStageSwapEquiv R i s t j).toRingHom.comp (actualLocalizedStageProductRight R i s t j) =
      actualLocalizedStageProductLeft R i t s j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (actualStageRing R j.right) t))
  apply RingHom.ext
  intro x
  change (actualLocalizedStageSwapEquiv R i s t j) (actualLocalizedStageProductRight R i s t j (algebraMap _ _ x)) =
    actualLocalizedStageProductLeft R i t s j (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedStageSwapEquiv_numerator, actualLocalizedStageSwapEquiv_symm_numerator,
    actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator]

theorem actualLocalizedFullSwap_left :
    (actualLocalizedFullSwapEquiv R i s t).toRingHom.comp (actualLocalizedFullProductLeft R i s t) =
      actualLocalizedFullProductRight R i t s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))
  apply RingHom.ext
  intro x
  change (actualLocalizedFullSwapEquiv R i s t) (actualLocalizedFullProductLeft R i s t (algebraMap _ _ x)) =
    actualLocalizedFullProductRight R i t s (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedFullSwapEquiv_numerator, actualLocalizedFullSwapEquiv_symm_numerator,
    actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator]

theorem actualLocalizedFullSwap_right :
    (actualLocalizedFullSwapEquiv R i s t).toRingHom.comp (actualLocalizedFullProductRight R i s t) =
      actualLocalizedFullProductLeft R i t s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t))
  apply RingHom.ext
  intro x
  change (actualLocalizedFullSwapEquiv R i s t) (actualLocalizedFullProductRight R i s t (algebraMap _ _ x)) =
    actualLocalizedFullProductLeft R i t s (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedFullSwapEquiv_numerator, actualLocalizedFullSwapEquiv_symm_numerator,
    actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator]


end VasiuICM.StandardModularUniversalProjectiveCurve

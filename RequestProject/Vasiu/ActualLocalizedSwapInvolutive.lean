import RequestProject.Vasiu.ActualLocalizedSwapEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSwapInvolutive_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSwapInvolutive_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedStageSwap_involutive (j : Under i) :
    (actualLocalizedStageSwapEquiv R i t s j).toRingHom.comp (actualLocalizedStageSwapEquiv R i s t j).toRingHom =
      RingHom.id (actualLocalizedStageRing R i (s*t) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t)))
  apply RingHom.ext
  intro x
  change (actualLocalizedStageSwapEquiv R i t s j) ((actualLocalizedStageSwapEquiv R i s t j) (algebraMap _ _ x)) =
    algebraMap _ _ x
  rw [actualLocalizedStageSwapEquiv_numerator, actualLocalizedStageSwapEquiv_numerator]

theorem actualLocalizedFullSwap_involutive :
    (actualLocalizedFullSwapEquiv R i t s).toRingHom.comp (actualLocalizedFullSwapEquiv R i s t).toRingHom =
      RingHom.id (actualLocalizedFullRing R i (s*t)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (s*t)))
  apply RingHom.ext
  intro x
  change (actualLocalizedFullSwapEquiv R i t s) ((actualLocalizedFullSwapEquiv R i s t) (algebraMap _ _ x)) =
    algebraMap _ _ x
  rw [actualLocalizedFullSwapEquiv_numerator, actualLocalizedFullSwapEquiv_numerator]


end VasiuICM.StandardModularUniversalProjectiveCurve

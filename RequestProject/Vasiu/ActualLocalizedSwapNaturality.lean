import RequestProject.Vasiu.ActualLocalizedSwapEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSwapNaturality_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSwapNaturality_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedSwap_full (j : Under i) :
    (actualLocalizedStageToFull R i (t*s) j).comp (actualLocalizedStageSwapEquiv R i s t j).toRingHom =
      (actualLocalizedFullSwapEquiv R i s t).toRingHom.comp (actualLocalizedStageToFull R i (s*t) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageToFull R i (t*s) j
      ((actualLocalizedStageSwapEquiv R i s t j) (algebraMap _ _ x)) =
    (actualLocalizedFullSwapEquiv R i s t)
      (actualLocalizedStageToFull R i (s*t) j (algebraMap _ _ x))
  simp only [actualLocalizedStageSwapEquiv_numerator, actualLocalizedStageToFull_numerator,
    actualLocalizedFullSwapEquiv_numerator]

theorem actualLocalizedSwap_transition {j k : Under i} (h : j ⟶ k) :
    (actualLocalizedStageTransition R i (t*s) h).comp (actualLocalizedStageSwapEquiv R i s t j).toRingHom =
      (actualLocalizedStageSwapEquiv R i s t k).toRingHom.comp (actualLocalizedStageTransition R i (s*t) h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageTransition R i (t*s) h
      ((actualLocalizedStageSwapEquiv R i s t j) (algebraMap _ _ x)) =
    (actualLocalizedStageSwapEquiv R i s t k)
      (actualLocalizedStageTransition R i (s*t) h (algebraMap _ _ x))
  simp only [actualLocalizedStageSwapEquiv_numerator, actualLocalizedStageTransition_numerator]


end VasiuICM.StandardModularUniversalProjectiveCurve

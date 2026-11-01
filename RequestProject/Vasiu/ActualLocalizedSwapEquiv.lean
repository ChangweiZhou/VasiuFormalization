import RequestProject.Vasiu.ActualLocalizedProductLegs

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSwapEquiv_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSwapEquiv_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

def actualLocalizedStageSwapEquiv (j : Under i) : actualLocalizedStageRing R i (s*t) j ≃ₐ[actualStageRing R j.right] actualLocalizedStageRing R i (t*s) j := by
  letI := actualLocalizedStageProduct_away R i s t j
  letI : IsLocalization.Away ((algebraMap (actualStageRing R i) (actualStageRing R j.right) s) * (algebraMap (actualStageRing R i) (actualStageRing R j.right) t)) (actualLocalizedStageRing R i (t*s) j) := by
    rw [mul_comm]
    exact actualLocalizedStageProduct_away R i t s j
  exact IsLocalization.algEquiv (Submonoid.powers ((algebraMap (actualStageRing R i) (actualStageRing R j.right) s) * (algebraMap (actualStageRing R i) (actualStageRing R j.right) t))) _ _

theorem actualLocalizedStageSwapEquiv_numerator (j : Under i) (x : actualStageRing R j.right) :
    (actualLocalizedStageSwapEquiv R i s t j) (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedStageSwapEquiv R i s t j).commutes x

theorem actualLocalizedStageSwapEquiv_symm_numerator (j : Under i) (x : actualStageRing R j.right) :
    (actualLocalizedStageSwapEquiv R i s t j).symm (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedStageSwapEquiv R i s t j).symm.commutes x

def actualLocalizedFullSwapEquiv : actualLocalizedFullRing R i (s*t) ≃ₐ[originalPrescribedDrinfeldLimitRing R] actualLocalizedFullRing R i (t*s) := by
  letI := actualLocalizedFullProduct_away R i s t
  letI : IsLocalization.Away ((algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s) * (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t)) (actualLocalizedFullRing R i (t*s)) := by
    rw [mul_comm]
    exact actualLocalizedFullProduct_away R i t s
  exact IsLocalization.algEquiv (Submonoid.powers ((algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s) * (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t))) _ _

theorem actualLocalizedFullSwapEquiv_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    (actualLocalizedFullSwapEquiv R i s t) (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedFullSwapEquiv R i s t).commutes x

theorem actualLocalizedFullSwapEquiv_symm_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    (actualLocalizedFullSwapEquiv R i s t).symm (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedFullSwapEquiv R i s t).symm.commutes x


end VasiuICM.StandardModularUniversalProjectiveCurve

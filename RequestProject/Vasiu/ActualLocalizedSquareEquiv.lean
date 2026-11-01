import RequestProject.Vasiu.ActualLocalizedProductLegs

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSquareEquiv_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSquareEquiv_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

def actualLocalizedStageSquareEquiv (j : Under i) : actualLocalizedStageRing R i (s*s) j ≃ₐ[actualStageRing R j.right] actualLocalizedStageRing R i s j := by
  letI := actualLocalizedStageProduct_away R i s s j
  letI : IsLocalization.Away ((algebraMap (actualStageRing R i) (actualStageRing R j.right) s) * (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)) (actualLocalizedStageRing R i s j) :=
    IsLocalization.Away.mul_of_isUnit (algebraMap (actualStageRing R i) (actualStageRing R j.right) s) (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)
      (IsLocalization.Away.algebraMap_isUnit (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
  exact IsLocalization.algEquiv (Submonoid.powers ((algebraMap (actualStageRing R i) (actualStageRing R j.right) s) * (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))) _ _

theorem actualLocalizedStageSquareEquiv_numerator (j : Under i) (x : actualStageRing R j.right) :
    (actualLocalizedStageSquareEquiv R i s j) (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedStageSquareEquiv R i s j).commutes x

theorem actualLocalizedStageSquareEquiv_symm_numerator (j : Under i) (x : actualStageRing R j.right) :
    (actualLocalizedStageSquareEquiv R i s j).symm (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedStageSquareEquiv R i s j).symm.commutes x

def actualLocalizedFullSquareEquiv : actualLocalizedFullRing R i (s*s) ≃ₐ[originalPrescribedDrinfeldLimitRing R] actualLocalizedFullRing R i s := by
  letI := actualLocalizedFullProduct_away R i s s
  letI : IsLocalization.Away ((algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s) * (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)) (actualLocalizedFullRing R i s) :=
    IsLocalization.Away.mul_of_isUnit (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s) (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)
      (IsLocalization.Away.algebraMap_isUnit (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))
  exact IsLocalization.algEquiv (Submonoid.powers ((algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s) * (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))) _ _

theorem actualLocalizedFullSquareEquiv_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    (actualLocalizedFullSquareEquiv R i s) (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedFullSquareEquiv R i s).commutes x

theorem actualLocalizedFullSquareEquiv_symm_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    (actualLocalizedFullSquareEquiv R i s).symm (algebraMap _ _ x) = algebraMap _ _ x :=
  (actualLocalizedFullSquareEquiv R i s).symm.commutes x


end VasiuICM.StandardModularUniversalProjectiveCurve

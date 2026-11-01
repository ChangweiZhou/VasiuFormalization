import RequestProject.Vasiu.ActualLocalizedSquareEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSquareLegs_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSquareLegs_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedStageSquare_left (j : Under i) :
    (actualLocalizedStageSquareEquiv R i s j).symm.toRingHom = actualLocalizedStageProductLeft R i s s j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
  apply RingHom.ext
  intro x
  change (actualLocalizedStageSquareEquiv R i s j).symm (algebraMap _ _ x) =
    actualLocalizedStageProductLeft R i s s j (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedStageSquareEquiv_numerator, actualLocalizedStageSquareEquiv_symm_numerator,
    actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator]

theorem actualLocalizedStageSquare_right (j : Under i) :
    (actualLocalizedStageSquareEquiv R i s j).symm.toRingHom = actualLocalizedStageProductRight R i s s j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
  apply RingHom.ext
  intro x
  change (actualLocalizedStageSquareEquiv R i s j).symm (algebraMap _ _ x) =
    actualLocalizedStageProductRight R i s s j (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedStageSquareEquiv_numerator, actualLocalizedStageSquareEquiv_symm_numerator,
    actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator]

theorem actualLocalizedFullSquare_left :
    (actualLocalizedFullSquareEquiv R i s).symm.toRingHom = actualLocalizedFullProductLeft R i s s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))
  apply RingHom.ext
  intro x
  change (actualLocalizedFullSquareEquiv R i s).symm (algebraMap _ _ x) =
    actualLocalizedFullProductLeft R i s s (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedFullSquareEquiv_numerator, actualLocalizedFullSquareEquiv_symm_numerator,
    actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator]

theorem actualLocalizedFullSquare_right :
    (actualLocalizedFullSquareEquiv R i s).symm.toRingHom = actualLocalizedFullProductRight R i s s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))
  apply RingHom.ext
  intro x
  change (actualLocalizedFullSquareEquiv R i s).symm (algebraMap _ _ x) =
    actualLocalizedFullProductRight R i s s (algebraMap _ _ x)
  simp only [RingHom.comp_apply, 
    actualLocalizedFullSquareEquiv_numerator, actualLocalizedFullSquareEquiv_symm_numerator,
    actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator]


end VasiuICM.StandardModularUniversalProjectiveCurve

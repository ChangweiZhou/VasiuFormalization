import RequestProject.Vasiu.ActualLocalizedSquareEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedSquareNaturality_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedSquareNaturality_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i)

theorem actualLocalizedSquare_full (j : Under i) :
    (actualLocalizedStageToFull R i s j).comp (actualLocalizedStageSquareEquiv R i s j).toRingHom =
      (actualLocalizedFullSquareEquiv R i s).toRingHom.comp (actualLocalizedStageToFull R i (s*s) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageToFull R i s j
      ((actualLocalizedStageSquareEquiv R i s j) (algebraMap _ _ x)) =
    (actualLocalizedFullSquareEquiv R i s)
      (actualLocalizedStageToFull R i (s*s) j (algebraMap _ _ x))
  simp only [actualLocalizedStageSquareEquiv_numerator, actualLocalizedStageToFull_numerator,
    actualLocalizedFullSquareEquiv_numerator]

theorem actualLocalizedSquare_transition {j k : Under i} (h : j ⟶ k) :
    (actualLocalizedStageTransition R i s h).comp (actualLocalizedStageSquareEquiv R i s j).toRingHom =
      (actualLocalizedStageSquareEquiv R i s k).toRingHom.comp (actualLocalizedStageTransition R i (s*s) h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageTransition R i s h
      ((actualLocalizedStageSquareEquiv R i s j) (algebraMap _ _ x)) =
    (actualLocalizedStageSquareEquiv R i s k)
      (actualLocalizedStageTransition R i (s*s) h (algebraMap _ _ x))
  simp only [actualLocalizedStageSquareEquiv_numerator, actualLocalizedStageTransition_numerator]


end VasiuICM.StandardModularUniversalProjectiveCurve

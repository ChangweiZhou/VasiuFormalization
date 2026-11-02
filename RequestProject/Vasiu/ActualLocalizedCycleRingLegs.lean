import RequestProject.Vasiu.ActualLocalizedCycleEquiv

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleRingLegs_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleRingLegs_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

theorem actualLocalizedStageCycle_pair12 (j : Under i) :
    (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp (actualLocalizedStagePair12ToTriple R i t u s j) =
      actualLocalizedStagePair23ToTriple R i s t u j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (t*u)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageCycleEquiv R i s t u j
    (actualLocalizedStagePair12ToTriple R i t u s j (algebraMap _ _ x)) =
    actualLocalizedStagePair23ToTriple R i s t u j (algebraMap _ _ x)
  simp only [actualLocalizedStagePair12ToTriple_numerator,
    actualLocalizedStagePair23ToTriple_numerator,
    actualLocalizedStageCycleEquiv_numerator, actualLocalizedStageSwapEquiv_numerator]

theorem actualLocalizedStageCycle_pair13 (j : Under i) :
    (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp (actualLocalizedStagePair13ToTriple R i t u s j) =
      (actualLocalizedStagePair12ToTriple R i s t u j).comp (actualLocalizedStageSwapEquiv R i t s j).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (t*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageCycleEquiv R i s t u j
    (actualLocalizedStagePair13ToTriple R i t u s j (algebraMap _ _ x)) =
    actualLocalizedStagePair12ToTriple R i s t u j
      (actualLocalizedStageSwapEquiv R i t s j (algebraMap _ _ x))
  simp only [actualLocalizedStagePair13ToTriple_numerator,
    actualLocalizedStagePair12ToTriple_numerator,
    actualLocalizedStageCycleEquiv_numerator, actualLocalizedStageSwapEquiv_numerator]

theorem actualLocalizedStageCycle_pair23 (j : Under i) :
    (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp (actualLocalizedStagePair23ToTriple R i t u s j) =
      (actualLocalizedStagePair13ToTriple R i s t u j).comp (actualLocalizedStageSwapEquiv R i u s j).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (u*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedStageCycleEquiv R i s t u j
    (actualLocalizedStagePair23ToTriple R i t u s j (algebraMap _ _ x)) =
    actualLocalizedStagePair13ToTriple R i s t u j
      (actualLocalizedStageSwapEquiv R i u s j (algebraMap _ _ x))
  simp only [actualLocalizedStagePair23ToTriple_numerator,
    actualLocalizedStagePair13ToTriple_numerator,
    actualLocalizedStageCycleEquiv_numerator, actualLocalizedStageSwapEquiv_numerator]

theorem actualLocalizedFullCycle_pair12 :
    (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp (actualLocalizedFullPair12ToTriple R i t u s) =
      actualLocalizedFullPair23ToTriple R i s t u := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (t*u)))
  apply RingHom.ext
  intro x
  change actualLocalizedFullCycleEquiv R i s t u
    (actualLocalizedFullPair12ToTriple R i t u s (algebraMap _ _ x)) =
    actualLocalizedFullPair23ToTriple R i s t u (algebraMap _ _ x)
  simp only [actualLocalizedFullPair12ToTriple_numerator,
    actualLocalizedFullPair23ToTriple_numerator,
    actualLocalizedFullCycleEquiv_numerator, actualLocalizedFullSwapEquiv_numerator]

theorem actualLocalizedFullCycle_pair13 :
    (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp (actualLocalizedFullPair13ToTriple R i t u s) =
      (actualLocalizedFullPair12ToTriple R i s t u).comp (actualLocalizedFullSwapEquiv R i t s).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (t*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedFullCycleEquiv R i s t u
    (actualLocalizedFullPair13ToTriple R i t u s (algebraMap _ _ x)) =
    actualLocalizedFullPair12ToTriple R i s t u
      (actualLocalizedFullSwapEquiv R i t s (algebraMap _ _ x))
  simp only [actualLocalizedFullPair13ToTriple_numerator,
    actualLocalizedFullPair12ToTriple_numerator,
    actualLocalizedFullCycleEquiv_numerator, actualLocalizedFullSwapEquiv_numerator]

theorem actualLocalizedFullCycle_pair23 :
    (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp (actualLocalizedFullPair23ToTriple R i t u s) =
      (actualLocalizedFullPair13ToTriple R i s t u).comp (actualLocalizedFullSwapEquiv R i u s).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (u*s)))
  apply RingHom.ext
  intro x
  change actualLocalizedFullCycleEquiv R i s t u
    (actualLocalizedFullPair23ToTriple R i t u s (algebraMap _ _ x)) =
    actualLocalizedFullPair13ToTriple R i s t u
      (actualLocalizedFullSwapEquiv R i u s (algebraMap _ _ x))
  simp only [actualLocalizedFullPair23ToTriple_numerator,
    actualLocalizedFullPair13ToTriple_numerator,
    actualLocalizedFullCycleEquiv_numerator, actualLocalizedFullSwapEquiv_numerator]

end VasiuICM.StandardModularUniversalProjectiveCurve

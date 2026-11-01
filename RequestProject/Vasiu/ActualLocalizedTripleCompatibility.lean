import RequestProject.Vasiu.ActualLocalizedTripleLegs

/- Focused construction. The two possible pair routes from each single patch
agree in one fixed triple ring, both at the actual stage and the original full ring. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance tripleCompatFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance tripleCompatTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i) (j : Under i)

theorem actualLocalizedStageTriple_first_routes :
    (actualLocalizedStagePair12ToTriple R i s t u j).comp
      (actualLocalizedStageProductLeft R i s t j) =
    (actualLocalizedStagePair13ToTriple R i s t u j).comp
      (actualLocalizedStageProductLeft R i s u j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStageProductLeft_numerator,
    actualLocalizedStageProductLeft_numerator,
    actualLocalizedStagePair12ToTriple_numerator, actualLocalizedStagePair13ToTriple_numerator]

theorem actualLocalizedFullTriple_first_routes :
    (actualLocalizedFullPair12ToTriple R i s t u).comp
      (actualLocalizedFullProductLeft R i s t) =
    (actualLocalizedFullPair13ToTriple R i s t u).comp
      (actualLocalizedFullProductLeft R i s u) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedFullProductLeft_numerator,
    actualLocalizedFullProductLeft_numerator,
    actualLocalizedFullPair12ToTriple_numerator, actualLocalizedFullPair13ToTriple_numerator]

theorem actualLocalizedStageTriple_second_routes :
    (actualLocalizedStagePair12ToTriple R i s t u j).comp
      (actualLocalizedStageProductRight R i s t j) =
    (actualLocalizedStagePair23ToTriple R i s t u j).comp
      (actualLocalizedStageProductLeft R i t u j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) t))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStageProductRight_numerator,
    actualLocalizedStageProductLeft_numerator,
    actualLocalizedStagePair12ToTriple_numerator, actualLocalizedStagePair23ToTriple_numerator]

theorem actualLocalizedFullTriple_second_routes :
    (actualLocalizedFullPair12ToTriple R i s t u).comp
      (actualLocalizedFullProductRight R i s t) =
    (actualLocalizedFullPair23ToTriple R i s t u).comp
      (actualLocalizedFullProductLeft R i t u) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedFullProductRight_numerator,
    actualLocalizedFullProductLeft_numerator,
    actualLocalizedFullPair12ToTriple_numerator, actualLocalizedFullPair23ToTriple_numerator]

theorem actualLocalizedStageTriple_third_routes :
    (actualLocalizedStagePair13ToTriple R i s t u j).comp
      (actualLocalizedStageProductRight R i s u j) =
    (actualLocalizedStagePair23ToTriple R i s t u j).comp
      (actualLocalizedStageProductRight R i t u j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) u))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStageProductRight_numerator,
    actualLocalizedStageProductRight_numerator,
    actualLocalizedStagePair13ToTriple_numerator, actualLocalizedStagePair23ToTriple_numerator]

theorem actualLocalizedFullTriple_third_routes :
    (actualLocalizedFullPair13ToTriple R i s t u).comp
      (actualLocalizedFullProductRight R i s u) =
    (actualLocalizedFullPair23ToTriple R i s t u).comp
      (actualLocalizedFullProductRight R i t u) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) u))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedFullProductRight_numerator,
    actualLocalizedFullProductRight_numerator,
    actualLocalizedFullPair13ToTriple_numerator, actualLocalizedFullPair23ToTriple_numerator]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageTriple_first_routes
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageTriple_second_routes
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageTriple_third_routes
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFullTriple_first_routes
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFullTriple_second_routes
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFullTriple_third_routes

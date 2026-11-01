import RequestProject.Reuse.ChosenAwayFactorMap
import RequestProject.Vasiu.ActualLocalizedProductLegs

/- Focused construction. Every target below is literally the chosen localization
at ((s*t)*u). No replacement of a dependent ring by reassociation is used. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance tripleLegFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance tripleLegTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i) (j : Under i)

private theorem pair12_dvd_triple : s*t ∣ (s*t)*u := ⟨u,rfl⟩
private theorem pair13_dvd_triple : s*u ∣ (s*t)*u := by
  refine ⟨t,?_⟩
  simp only [mul_assoc, mul_comm u t]
private theorem pair23_dvd_triple : t*u ∣ (s*t)*u := by
  refine ⟨s,?_⟩
  ac_rfl

def actualLocalizedStagePair12ToTriple :
    actualLocalizedStageRing R i (s*t) j →+* actualLocalizedStageRing R i ((s*t)*u) j :=
  chosenAwayFactorMap (actualStageRing R j.right)
    (actualLocalizedStageRing R i (s*t) j) (actualLocalizedStageRing R i ((s*t)*u) j)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t))
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((s*t)*u))
    (map_dvd (algebraMap (actualStageRing R i) (actualStageRing R j.right)) (pair12_dvd_triple R i s t u))

@[simp] theorem actualLocalizedStagePair12ToTriple_numerator (x : actualStageRing R j.right) :
    actualLocalizedStagePair12ToTriple R i s t u j (algebraMap _ _ x) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i ((s*t)*u) j) x :=
  chosenAwayFactorMap_numerator _ _ _ _ _ _ x

def actualLocalizedFullPair12ToTriple :
    actualLocalizedFullRing R i (s*t) →+* actualLocalizedFullRing R i ((s*t)*u) :=
  chosenAwayFactorMap (originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedFullRing R i (s*t)) (actualLocalizedFullRing R i ((s*t)*u))
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (s*t))
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) ((s*t)*u))
    (map_dvd (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R)) (pair12_dvd_triple R i s t u))

@[simp] theorem actualLocalizedFullPair12ToTriple_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullPair12ToTriple R i s t u (algebraMap _ _ x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i ((s*t)*u)) x :=
  chosenAwayFactorMap_numerator _ _ _ _ _ _ x

theorem actualLocalizedPair12ToTriple_full :
    (actualLocalizedStageToFull R i ((s*t)*u) j).comp
      (actualLocalizedStagePair12ToTriple R i s t u j) =
    (actualLocalizedFullPair12ToTriple R i s t u).comp
      (actualLocalizedStageToFull R i (s*t) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStagePair12ToTriple_numerator,
    actualLocalizedStageToFull_numerator, actualLocalizedFullPair12ToTriple_numerator]

def actualLocalizedStagePair13ToTriple :
    actualLocalizedStageRing R i (s*u) j →+* actualLocalizedStageRing R i ((s*t)*u) j :=
  chosenAwayFactorMap (actualStageRing R j.right)
    (actualLocalizedStageRing R i (s*u) j) (actualLocalizedStageRing R i ((s*t)*u) j)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*u))
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((s*t)*u))
    (map_dvd (algebraMap (actualStageRing R i) (actualStageRing R j.right)) (pair13_dvd_triple R i s t u))

@[simp] theorem actualLocalizedStagePair13ToTriple_numerator (x : actualStageRing R j.right) :
    actualLocalizedStagePair13ToTriple R i s t u j (algebraMap _ _ x) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i ((s*t)*u) j) x :=
  chosenAwayFactorMap_numerator _ _ _ _ _ _ x

def actualLocalizedFullPair13ToTriple :
    actualLocalizedFullRing R i (s*u) →+* actualLocalizedFullRing R i ((s*t)*u) :=
  chosenAwayFactorMap (originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedFullRing R i (s*u)) (actualLocalizedFullRing R i ((s*t)*u))
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (s*u))
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) ((s*t)*u))
    (map_dvd (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R)) (pair13_dvd_triple R i s t u))

@[simp] theorem actualLocalizedFullPair13ToTriple_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullPair13ToTriple R i s t u (algebraMap _ _ x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i ((s*t)*u)) x :=
  chosenAwayFactorMap_numerator _ _ _ _ _ _ x

theorem actualLocalizedPair13ToTriple_full :
    (actualLocalizedStageToFull R i ((s*t)*u) j).comp
      (actualLocalizedStagePair13ToTriple R i s t u j) =
    (actualLocalizedFullPair13ToTriple R i s t u).comp
      (actualLocalizedStageToFull R i (s*u) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*u)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStagePair13ToTriple_numerator,
    actualLocalizedStageToFull_numerator, actualLocalizedFullPair13ToTriple_numerator]

def actualLocalizedStagePair23ToTriple :
    actualLocalizedStageRing R i (t*u) j →+* actualLocalizedStageRing R i ((s*t)*u) j :=
  chosenAwayFactorMap (actualStageRing R j.right)
    (actualLocalizedStageRing R i (t*u) j) (actualLocalizedStageRing R i ((s*t)*u) j)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (t*u))
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) ((s*t)*u))
    (map_dvd (algebraMap (actualStageRing R i) (actualStageRing R j.right)) (pair23_dvd_triple R i s t u))

@[simp] theorem actualLocalizedStagePair23ToTriple_numerator (x : actualStageRing R j.right) :
    actualLocalizedStagePair23ToTriple R i s t u j (algebraMap _ _ x) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i ((s*t)*u) j) x :=
  chosenAwayFactorMap_numerator _ _ _ _ _ _ x

def actualLocalizedFullPair23ToTriple :
    actualLocalizedFullRing R i (t*u) →+* actualLocalizedFullRing R i ((s*t)*u) :=
  chosenAwayFactorMap (originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedFullRing R i (t*u)) (actualLocalizedFullRing R i ((s*t)*u))
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) (t*u))
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) ((s*t)*u))
    (map_dvd (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R)) (pair23_dvd_triple R i s t u))

@[simp] theorem actualLocalizedFullPair23ToTriple_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullPair23ToTriple R i s t u (algebraMap _ _ x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i ((s*t)*u)) x :=
  chosenAwayFactorMap_numerator _ _ _ _ _ _ x

theorem actualLocalizedPair23ToTriple_full :
    (actualLocalizedStageToFull R i ((s*t)*u) j).comp
      (actualLocalizedStagePair23ToTriple R i s t u j) =
    (actualLocalizedFullPair23ToTriple R i s t u).comp
      (actualLocalizedStageToFull R i (t*u) j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (t*u)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStagePair23ToTriple_numerator,
    actualLocalizedStageToFull_numerator, actualLocalizedFullPair23ToTriple_numerator]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedPair12ToTriple_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedPair13ToTriple_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedPair23ToTriple_full

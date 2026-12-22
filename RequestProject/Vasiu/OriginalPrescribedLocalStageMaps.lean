import RequestProject.Vasiu.OriginalPrescribedLimitRingRepresentatives
import Mathlib.RingTheory.Localization.AtPrime.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual contractions of a prime of the original full ring and the induced
local-ring maps. No replacement limit or additional geometric premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

def originalStagePrime (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier :=
  P.comap (originalPrescribedLevelToLimitRing R i)
instance originalStagePrime_isPrime (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalStagePrime R P i).IsPrime := by
  dsimp only [originalStagePrime]
  infer_instance
abbrev originalStageLocalRing (i : ThreeDivisibleUnitDrinfeldLevel R) :=
  Localization.AtPrime (originalStagePrime R P i)

def originalStageLocalToFull (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalStageLocalRing R P i →+* Localization.AtPrime P :=
  Localization.localRingHom (originalStagePrime R P i) P
    (originalPrescribedLevelToLimitRing R i) rfl

theorem originalStagePrime_transition {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalStagePrime R P i = (originalStagePrime R P j).comap
      ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h)).hom := by
  ext a
  change originalPrescribedLevelToLimitRing R i a ∈ P ↔
    originalPrescribedLevelToLimitRing R j
      ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a) ∈ P
  rw [originalPrescribedLevelToLimitRing_transition R h]

def originalStageLocalTransition {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalStageLocalRing R P i →+* originalStageLocalRing R P j :=
  Localization.localRingHom (originalStagePrime R P i) (originalStagePrime R P j)
    ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h)).hom
    (originalStagePrime_transition R P h)

@[simp] theorem originalStageLocalToFull_algebraMap
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (a : (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) :
    originalStageLocalToFull R P i (algebraMap _ _ a) =
      algebraMap _ (Localization.AtPrime P) (originalPrescribedLevelToLimitRing R i a) :=
  Localization.localRingHom_to_map _ _ _ _ a

@[simp] theorem originalStageLocalTransition_algebraMap
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j)
    (a : (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) :
    originalStageLocalTransition R P h (algebraMap _ _ a) =
      algebraMap (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier (originalStageLocalRing R P j)
        ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a) :=
  Localization.localRingHom_to_map _ _ _ _ a

theorem originalStageLocalToFull_comp_transition
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    (originalStageLocalToFull R P j).comp (originalStageLocalTransition R P h) =
      originalStageLocalToFull R P i := by
  apply IsLocalization.ringHom_ext (originalStagePrime R P i).primeCompl
  ext a
  simp only [RingHom.comp_apply, originalStageLocalTransition_algebraMap,
    originalStageLocalToFull_algebraMap, originalPrescribedLevelToLimitRing_transition]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStagePrime_transition
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocalToFull_comp_transition

import RequestProject.Vasiu.OriginalPrescribedLocalStageMaps
import RequestProject.Vasiu.OriginalPrescribedLimitCoefficientAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual local coefficient ring and compatible local algebra towers into the
contracted finite stages and the literal original full localization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

def originalCoefficientPrime : Ideal (CoordinateRing R) :=
  P.comap (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R))
instance originalCoefficientPrime_isPrime : (originalCoefficientPrime R P).IsPrime := by
  dsimp only [originalCoefficientPrime]
  infer_instance
abbrev originalCoefficientLocalRing := Localization.AtPrime (originalCoefficientPrime R P)

theorem originalCoefficientPrime_stage (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalCoefficientPrime R P = (originalStagePrime R P i).comap
      (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) := by
  ext x
  change algebraMap (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R) x ∈ P ↔
    originalPrescribedLevelToLimitRing R i
      (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier x) ∈ P
  rw [← (originalPrescribedLevelToLimitAlgHom R i).commutes x]
  rfl

def originalCoefficientLocalToStage (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalCoefficientLocalRing R P →+* originalStageLocalRing R P i :=
  Localization.localRingHom (originalCoefficientPrime R P) (originalStagePrime R P i)
    (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
    (originalCoefficientPrime_stage R P i)
def originalCoefficientLocalToFull :
    originalCoefficientLocalRing R P →+* Localization.AtPrime P :=
  Localization.localRingHom (originalCoefficientPrime R P) P
    (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R)) rfl

instance originalCoefficientLocalStageAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (originalCoefficientLocalRing R P) (originalStageLocalRing R P i) :=
  (originalCoefficientLocalToStage R P i).toAlgebra
instance originalCoefficientLocalFullAlgebra :
    Algebra (originalCoefficientLocalRing R P) (Localization.AtPrime P) :=
  (originalCoefficientLocalToFull R P).toAlgebra
instance originalStageLocalFullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (originalStageLocalRing R P i) (Localization.AtPrime P) :=
  (originalStageLocalToFull R P i).toAlgebra

instance originalCoefficientLocalToStage_isLocalHom (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsLocalHom (originalCoefficientLocalToStage R P i) := by
  dsimp only [originalCoefficientLocalToStage]
  infer_instance
instance originalCoefficientLocalToFull_isLocalHom :
    IsLocalHom (originalCoefficientLocalToFull R P) := by
  dsimp only [originalCoefficientLocalToFull]
  infer_instance
instance originalStageLocalToFull_isLocalHom (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsLocalHom (originalStageLocalToFull R P i) := by
  dsimp only [originalStageLocalToFull]
  infer_instance

instance originalCoefficientLocalStageTower (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsScalarTower (CoordinateRing R) (originalCoefficientLocalRing R P)
      (originalStageLocalRing R P i) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (CoordinateRing R) (originalStageLocalRing R P i) x =
      originalCoefficientLocalToStage R P i (algebraMap _ _ x)
    rw [originalCoefficientLocalToStage, Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
      (originalStageLocalRing R P i) x

instance originalCoefficientLocalFullTower :
    IsScalarTower (CoordinateRing R) (originalCoefficientLocalRing R P)
      (Localization.AtPrime P) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (CoordinateRing R) (Localization.AtPrime P) x =
      originalCoefficientLocalToFull R P (algebraMap _ _ x)
    rw [originalCoefficientLocalToFull, Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply (CoordinateRing R)
      (originalPrescribedDrinfeldLimitRing R) (Localization.AtPrime P) x

instance originalStageLocalFullCoefficientTower (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsScalarTower (CoordinateRing R) (originalStageLocalRing R P i) (Localization.AtPrime P) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (CoordinateRing R) (Localization.AtPrime P) x =
      originalStageLocalToFull R P i (algebraMap (CoordinateRing R) (originalStageLocalRing R P i) x)
    rw [IsScalarTower.algebraMap_apply (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
      (originalStageLocalRing R P i), originalStageLocalToFull_algebraMap]
    have hc : originalPrescribedLevelToLimitRing R i
        (algebraMap (CoordinateRing R) (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier x) =
        algebraMap (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R) x :=
      (originalPrescribedLevelToLimitAlgHom R i).commutes x
    rw [hc]
    exact IsScalarTower.algebraMap_apply (CoordinateRing R)
      (originalPrescribedDrinfeldLimitRing R) (Localization.AtPrime P) x

theorem originalCoefficientLocalToFull_factor (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalStageLocalToFull R P i).comp (originalCoefficientLocalToStage R P i) =
      originalCoefficientLocalToFull R P := by
  apply IsLocalization.ringHom_ext (originalCoefficientPrime R P).primeCompl
  ext x
  simp only [RingHom.comp_apply, originalCoefficientLocalToStage,
    originalCoefficientLocalToFull, Localization.localRingHom_to_map,
    originalStageLocalToFull_algebraMap]
  exact congrArg (algebraMap (originalPrescribedDrinfeldLimitRing R) (Localization.AtPrime P))
    ((originalPrescribedLevelToLimitAlgHom R i).commutes x)

instance originalLocalStageFullTower (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsScalarTower (originalCoefficientLocalRing R P) (originalStageLocalRing R P i)
      (Localization.AtPrime P) :=
  IsScalarTower.of_algebraMap_eq' (originalCoefficientLocalToFull_factor R P i).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientLocalToFull_factor

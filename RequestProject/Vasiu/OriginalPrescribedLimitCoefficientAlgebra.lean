import RequestProject.Vasiu.OriginalPrescribedLimitIntegral
import Mathlib.RingTheory.Etale.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual coefficient algebra structure and algebra maps on the literal ring
colimit. These are the original structural map, not a replacement colimit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

instance originalPrescribedLimitCoefficientAlgebra :
    Algebra (CoordinateRing R) (originalPrescribedDrinfeldLimitRing R) :=
  (originalPrescribedLimitCoefficientHom R).hom.toAlgebra

def originalPrescribedLevelToLimitAlgHom (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier →ₐ[CoordinateRing R]
      originalPrescribedDrinfeldLimitRing R where
  __ := originalPrescribedLevelToLimitRing R i
  commutes' r := by
    exact congrArg (fun f : CommRingCat.of (CoordinateRing R) ⟶
      originalPrescribedDrinfeldLimitRing R => f r)
      (originalPrescribedLimitCoefficientHom_factor R i)

def originalPrescribedDiagramMapAlgHom {i j : ThreeDivisibleUnitDrinfeldLevel R} (f : i ⟶ j) :
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier →ₐ[CoordinateRing R]
      (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier :=
  originalPrescribedDrinfeldTransition R (show i.val ≤ j.val from leOfHom f) i.property
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property)

 theorem originalPrescribedLevelToLimitAlgHom_comp
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (f : i ⟶ j) :
    (originalPrescribedLevelToLimitAlgHom R j).comp (originalPrescribedDiagramMapAlgHom R f) =
      originalPrescribedLevelToLimitAlgHom R i := by
  ext x
  exact originalPrescribedLevelToLimitRing_transition R (leOfHom f) x

 theorem originalPrescribedStage_formallyEtale (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra.FormallyEtale (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  have h : (algebraMap (CoordinateRing R) D.carrier).Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (D.coefficientSpec_finiteEtale i.property).2
  letI : Algebra.Etale (CoordinateRing R) D.carrier := RingHom.etale_algebraMap.mp h
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLevelToLimitAlgHom_comp
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedStage_formallyEtale

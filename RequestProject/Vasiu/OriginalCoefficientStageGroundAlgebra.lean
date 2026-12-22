import RequestProject.Vasiu.OriginalPrescribedCoefficientFamilyIso
import RequestProject.Vasiu.OriginalPrescribedStageMatrixPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)

local instance originalCoefficientStageGroundAlgebraInstance1 : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalCoefficientStageGroundAlgebraInstance2 : Algebra S E.carrier := outgoingSourceGroundAlgebra S E
/-- Canonical composed ground action; the S-native stage remains unchanged. -/
def originalCoefficientStageRestrictedGround : Algebra R E.carrier :=
  ((algebraMap S E.carrier).comp (algebraMap R S)).toAlgebra
local instance originalCoefficientStageGroundAlgebraInstance3 : Algebra R E.carrier := originalCoefficientStageRestrictedGround R S E
local instance originalCoefficientStageGroundAlgebraInstance4 : IsScalarTower R S E.carrier := IsScalarTower.of_algebraMap_eq' rfl

theorem originalPrescribedCoefficientStageRingHom_coefficient :
    (originalPrescribedCoefficientStageRingHom R S D E hn).comp
      (algebraMap (CoordinateRing R) D.carrier) =
    (algebraMap (CoordinateRing S) E.carrier).comp (coordMap R S) := by
  have hs := (originalPrescribedCoefficientStageMap_spec R S D E hn).1
  rw [D.baseMap_eq_spec, E.baseMap_eq_spec,
    ← originalPrescribedCoefficientStageRingHom_spec R S D E hn,
    ← Spec.map_comp, ← Spec.map_comp] at hs
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)

def originalPrescribedCoefficientStageGroundAlgHom : D.carrier →ₐ[R] E.carrier where
  toRingHom := originalPrescribedCoefficientStageRingHom R S D E hn
  commutes' r := by
    change originalPrescribedCoefficientStageRingHom R S D E hn
      (algebraMap (CoordinateRing R) D.carrier (algebraMap R (CoordinateRing R) r)) =
      algebraMap (CoordinateRing S) E.carrier
        (algebraMap S (CoordinateRing S) (algebraMap R S r))
    have hc := congrArg (fun f : CoordinateRing R →+* E.carrier =>
      f (algebraMap R (CoordinateRing R) r))
        (originalPrescribedCoefficientStageRingHom_coefficient R S D E hn)
    simpa only [RingHom.comp_apply, coordMap_algebraMap] using! hc

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientStageRingHom_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientStageGroundAlgHom

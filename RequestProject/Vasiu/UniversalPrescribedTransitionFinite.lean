import RequestProject.Vasiu.UniversalPrescribedThreePowerTransition
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The actual adjacent transition is finite. Its coefficient-map composite
is literally the already finite upper coefficient algebra; finite generation
then restricts along the actual transition ring map. No scalar map is replaced,
and no flatness statement is inferred. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedThreePowerTransition_finite (r : ℕ) :
    (prescribedThreePowerTransition R r).toRingHom.Finite := by
  have hcomp : (prescribedThreePowerTransition R r).toRingHom.comp
      (algebraMap (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier) =
      algebraMap (CoordinateRing R) (prescribedThreePowerAlgebra R (r+1)).carrier := by
    ext a
    exact (prescribedThreePowerTransition R r).commutes a
  apply RingHom.Finite.of_comp_finite
    (f := algebraMap (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier)
  rw [hcomp,RingHom.finite_algebraMap]
  infer_instance

theorem prescribedThreePowerTransitionMap_isFinite (r : ℕ) :
    IsFinite (prescribedThreePowerTransitionMap R r) := by
  rw [← prescribedThreePowerTransition_spec]
  exact (IsFinite.SpecMap_iff _).mpr (prescribedThreePowerTransition_finite R r)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_finite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionMap_isFinite

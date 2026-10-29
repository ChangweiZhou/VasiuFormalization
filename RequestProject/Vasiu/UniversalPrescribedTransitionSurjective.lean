import RequestProject.Vasiu.UniversalPrescribedTransitionGeometricLift
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

/-! Actual adjacent prescribed-level transitions are surjective. The geometric
lifting theorem applies at every actual lower point; the common criterion
uses an algebraic closure of its residue field to detect the underlying point.
No transition-surjectivity or nonempty-fibre hypothesis is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedThreePowerTransitionMap_surjective (r : ℕ) :
    Surjective (prescribedThreePowerTransitionMap R r) := by
  apply surjective_of_algClosed_relativeSpecializations
    (prescribedThreePowerTransitionMap R r) (prescribedThreePowerAlgebra R r).baseMap
  intro K hK hclosed hscalar u hu
  exact prescribedThreePowerTransition_geometric_lift R K r u hu

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionMap_surjective

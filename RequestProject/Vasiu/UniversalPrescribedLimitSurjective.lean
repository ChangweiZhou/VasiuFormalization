import RequestProject.Vasiu.AffineCofilteredLimitSurjective
import RequestProject.Vasiu.UniversalPrescribedAffineLimit
import RequestProject.Vasiu.UniversalPrescribedThreePowerSurjective
import RequestProject.Vasiu.UniversalPrescribedThreePowerFiniteEtale

/-! Surjectivity of the literal prescribed affine inverse-limit base map,
using the produced stage maps and actual limiting cone. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem prescribedThreePowerLimitBase_surjective :
    Surjective (prescribedThreePowerLimitBase R) := by
  letI (i : ℕᵒᵖ) : IsAffineHom ((prescribedThreePowerDiagramToBase R).app i) := by
    change IsAffineHom (prescribedThreePowerAlgebra R i.unop).baseMap
    letI := (prescribedThreePowerAlgebra R i.unop).baseMap_finiteEtale.1
    infer_instance
  letI (i : ℕᵒᵖ) : Surjective ((prescribedThreePowerDiagramToBase R).app i) :=
    prescribedThreePower_baseMap_surjective R i.unop
  apply affineCofilteredLimit_base_surjective
    (prescribedThreePowerDiagram R) (prescribedThreePowerDiagramToBase R)
    (prescribedThreePowerLimitCone R) (prescribedThreePowerLimitBase R) _
    (prescribedThreePowerLimitCone_isLimit R)
  intro i
  rw [prescribedThreePowerLimitCone_projection]
  exact prescribedThreePowerLimitProjection_over R i.unop

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitBase_surjective

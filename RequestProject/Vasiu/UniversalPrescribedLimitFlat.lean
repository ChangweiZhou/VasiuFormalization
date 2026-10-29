import RequestProject.Vasiu.UniversalPrescribedOverLimitCone
import RequestProject.Conditional.AffineTowerLimitFaithfullyFlat

/-! Flatness of the literal prescribed inverse-limit base map. The donor
applies to the constructed Over cone itself, not to a replacement limit.
No limit-flatness premise or altered scalar map is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem prescribedThreePowerLimitBase_flat :
    Flat (prescribedThreePowerLimitBase R) := by
  letI (i : (prescribedFiniteEtaleTower R).Level) :
      IsAffine ((prescribedFiniteEtaleTower R).obj i) := by
    change IsAffine (Spec (CommRingCat.of (prescribedThreePowerAlgebra R i).carrier))
    infer_instance
  exact (prescribedFiniteEtaleTower R).limit_hom_flat
    (prescribedThreePowerOverLimitCone R) (prescribedThreePowerOverLimitCone_isLimit R)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitBase_flat

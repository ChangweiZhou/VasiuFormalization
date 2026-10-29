import RequestProject.Vasiu.UniversalPrescribedThreePowerGeometricPoint
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

/-! Actual surjectivity of the prescribed higher-level parameter scheme over
the original universal level-three coefficient scheme. Every residue field
is tested through its algebraic closure using the produced geometric basis.
No flatness or transition-surjectivity is inferred. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedThreePower_baseMap_surjective (r : ℕ) :
    Surjective (prescribedThreePowerAlgebra R r).baseMap := by
  apply surjective_of_algClosed_affineSpecializations
  intro K hK hclosed hscalar
  exact exists_prescribedThreePower_geometricPoint R K r

theorem prescribedThreePower_coefficientSpec_surjective (r : ℕ) :
    Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) (prescribedThreePowerAlgebra R r).carrier))) := by
  rw [← (prescribedThreePowerAlgebra R r).baseMap_eq_spec]
  exact prescribedThreePower_baseMap_surjective R r

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePower_baseMap_surjective
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePower_coefficientSpec_surjective

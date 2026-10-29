import RequestProject.Vasiu.UniversalPrescribedAdjacentGeometricLift
import RequestProject.Vasiu.UniversalPrescribedThreePowerPointsExt
import RequestProject.Vasiu.UniversalPrescribedThreePowerTransition

/-! The produced upper geometric point maps to the GIVEN lower point under
the actual adjacent transition. Equality uses both original generator
readbacks and the proved uniqueness of the actual parameter/cut maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem prescribedThreePowerTransition_geometric_lift (r : ℕ)
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier))
    (hu : u ≫ (prescribedThreePowerAlgebra R r).baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) :
    ∃ v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (prescribedThreePowerAlgebra R (r+1)).carrier),
      v ≫ prescribedThreePowerTransitionMap R r = u := by
  obtain ⟨v,hv,hP,hQ⟩ := exists_prescribedThreePower_adjacent_geometricLift R K r u hu
  refine ⟨v,?_⟩
  apply (prescribedThreePowerAlgebra R r).points_ext
    (v ≫ prescribedThreePowerTransitionMap R r) u
  · rw [Category.assoc,prescribedThreePowerTransitionMap_over]
    exact hv
  · exact hu
  · rw [Category.assoc,prescribedThreePowerTransitionMap_first]
    exact hP
  · rw [Category.assoc,prescribedThreePowerTransitionMap_second]
    exact hQ

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_geometric_lift

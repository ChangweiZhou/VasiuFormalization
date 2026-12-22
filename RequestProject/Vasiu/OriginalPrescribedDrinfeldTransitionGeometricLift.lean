import RequestProject.Vasiu.OriginalPrescribedDrinfeldUpperGeometricLift
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The produced upper geometric point maps to the GIVEN lower point under
the actual adjacent transition. Equality uses both original generator
readbacks and the proved uniqueness of the actual parameter/cut maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem originalPrescribedDrinfeldTransition_geometric_lift
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of D.carrier))
    (hu : u ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) :
    ∃ v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of E.carrier),
      v ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E = u := by
  obtain ⟨v,hv,hP,hQ⟩ := exists_originalPrescribedDrinfeld_upper_geometricLift R K hij hthree D E u hu
  refine ⟨v,?_⟩
  apply D.points_ext
    (v ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E) u
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_over]
    exact hv
  · exact hu
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_first]
    exact hP
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_second]
    exact hQ

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_geometric_lift

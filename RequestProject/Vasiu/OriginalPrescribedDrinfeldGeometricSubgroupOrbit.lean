import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupPointSeparation
import RequestProject.Vasiu.OriginalPrescribedDrinfeldGeometricKernelOrbit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual unique subgroup orbits in the literal invariant quotient fibres. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem originalPrescribedDrinfeld_geometric_unique_subgroup_orbit
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
    (H : Subgroup (drinfeldReductionKernel hij))
    (u v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of E.carrier))
    (hu : u ≫ E.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (hv : v ≫ E.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (he : u ≫ originalKernelSubgroupQuotientProj R hij hthree D E H =
      v ≫ originalKernelSubgroupQuotientProj R hij hthree D E H) :
    ∃! C : H, u ≫ originalReductionKernelMap R hij hthree E C.val = v := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  have hbase := congrArg (fun f => f ≫ Spec.map (CommRingCat.ofHom
    (algebraMap D.carrier (originalKernelSubgroupInvariantAlgebra R hij hthree D E H)))) he
  have he' : u ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E =
      v ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E := by
    simpa only [Category.assoc, originalKernelSubgroupQuotientProj_over] using! hbase
  obtain ⟨C, hC, huniq⟩ := originalPrescribedDrinfeld_geometric_unique_kernel_orbit
    R K hij hthree D E u v hu hv he'
  have hmem : C ∈ H := originalKernelSubgroup_mem_of_point_agreement
    R hij hthree D E H u C (by rw [hC]; exact he.symm)
  refine ⟨⟨C,hmem⟩,hC,?_⟩
  intro C' hC'
  exact Subtype.ext (huniq C'.val hC')

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_geometric_unique_subgroup_orbit

import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupInvariantFiniteEtale
import RequestProject.Vasiu.FiniteEtaleInvariantQuotientProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual map from an original prescribed stage to its literal subgroup
invariant quotient. Its scalar triangle, finite étaleness and surjectivity are
proved from the original transition, without a supplied quotient package. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open FiniteGroupQuotient
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

def originalKernelSubgroupQuotientProj :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    Spec (CommRingCat.of E.carrier) ⟶
      Spec (CommRingCat.of (originalKernelSubgroupInvariantAlgebra R hij hthree D E H)) := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  exact Spec.map (CommRingCat.ofHom
    (originalKernelSubgroupInvariantAlgebra R hij hthree D E H).val.toRingHom)

theorem originalKernelSubgroupQuotientProj_over :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    originalKernelSubgroupQuotientProj R hij hthree D E H ≫
      Spec.map (CommRingCat.ofHom (algebraMap D.carrier
        (originalKernelSubgroupInvariantAlgebra R hij hthree D E H))) =
      originalPrescribedDrinfeldTransitionMap R hij hthree D E := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  unfold originalKernelSubgroupQuotientProj
  rw [← Spec.map_comp]
  exact originalPrescribedDrinfeldTransition_spec R hij hthree D E

theorem originalKernelSubgroupQuotientProj_finiteEtale_surjective :
    IsFinite (originalKernelSubgroupQuotientProj R hij hthree D E H) ∧
      Etale (originalKernelSubgroupQuotientProj R hij hthree D E H) ∧
      Surjective (originalKernelSubgroupQuotientProj R hij hthree D E H) := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  letI := originalReductionKernelRingAction R hij hthree E
  letI := originalReductionKernelTransitionSMulCommClass R hij hthree D E
  letI : SMul H E.carrier := ⟨fun h a => (h : drinfeldReductionKernel hij) • a⟩
  letI : SMulCommClass H D.carrier E.carrier :=
    ⟨fun h r a => smul_comm (h : drinfeldReductionKernel hij) r a⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  letI : Module.Finite D.carrier E.carrier :=
    originalPrescribedDrinfeldTransition_finite R hij hthree D E
  letI : Algebra.Etale D.carrier E.carrier :=
    originalPrescribedDrinfeldTransition_etale R hij hthree D E
  letI : Algebra.Etale D.carrier (FixedPoints.subalgebra D.carrier E.carrier H) :=
    (originalKernelSubgroupInvariantAlgebra_finite_etale R hij hthree D E H).2
  exact invariantQuotientProjection_finiteEtale_surjective D.carrier E.carrier H

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupQuotientProj_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupQuotientProj_finiteEtale_surjective

import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelAlgebraTorsor
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionFaithfullyFlat
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupInvariantFiniteFlat
import RequestProject.Vasiu.TorsorSubgroupInvariantFiniteEtale

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal subgroup-invariant algebras of the original prescribed transitions.
The canonical torsor and faithfully flat scalar structure are produced, not inputs.
No normality of the subgroup or invertibility of its order is assumed. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open FiniteGroupQuotient
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

theorem originalKernelSubgroupInvariantAlgebra_finite_etale :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    Module.Finite D.carrier (originalKernelSubgroupInvariantAlgebra R hij hthree D E H) ∧
      Algebra.Etale D.carrier (originalKernelSubgroupInvariantAlgebra R hij hthree D E H) := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  letI := originalReductionKernelRingAction R hij hthree E
  letI := originalReductionKernelTransitionSMulCommClass R hij hthree D E
  letI : SMul H E.carrier := ⟨fun h a => (h : drinfeldReductionKernel hij) • a⟩
  letI : SMulCommClass H D.carrier E.carrier :=
    ⟨fun h r a => smul_comm (h : drinfeldReductionKernel hij) r a⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  letI : Module.FaithfullyFlat D.carrier E.carrier :=
    originalPrescribedDrinfeldTransition_faithfullyFlat R hij hthree D E
  exact torsorSubgroupInvariants_finite_etale D.carrier E.carrier
    (drinfeldReductionKernel hij) H
      (originalReductionKernel_algebraTorsor R hij hthree D E)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupInvariantAlgebra_finite_etale

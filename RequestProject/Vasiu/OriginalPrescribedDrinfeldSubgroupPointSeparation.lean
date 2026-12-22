import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupQuotientProjection
import RequestProject.Vasiu.TorsorSubgroupInvariantPointSeparation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A full residual change element preserving an actual quotient point belongs
to the literal subgroup. The proof uses canonical invariant tensors, not a
geometric-point-only replacement of the quotient scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open FiniteGroupQuotient
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

theorem originalKernelSubgroup_mem_of_point_agreement
    {K : Type} [CommRing K] [Nontrivial K]
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of E.carrier))
    (C : drinfeldReductionKernel hij)
    (he : (u ≫ originalReductionKernelMap R hij hthree E C) ≫
      originalKernelSubgroupQuotientProj R hij hthree D E H =
        u ≫ originalKernelSubgroupQuotientProj R hij hthree D E H) : C ∈ H := by
  classical
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  letI := originalReductionKernelRingAction R hij hthree E
  letI := originalReductionKernelTransitionSMulCommClass R hij hthree D E
  letI : SMul H E.carrier := ⟨fun h a => (h : drinfeldReductionKernel hij) • a⟩
  letI : SMulCommClass H D.carrier E.carrier :=
    ⟨fun h r a => smul_comm (h : drinfeldReductionKernel hij) r a⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  letI := Fintype.ofFinite H
  letI : Module.FaithfullyFlat D.carrier E.carrier :=
    originalPrescribedDrinfeldTransition_faithfullyFlat R hij hthree D E
  apply subgroup_mem_of_invariant_point_agreement D.carrier E.carrier
    (drinfeldReductionKernel hij) H
    (originalReductionKernel_algebraTorsor R hij hthree D E) (Spec.preimage u).hom C
  intro b
  let inc := CommRingCat.ofHom
    (originalKernelSubgroupInvariantAlgebra R hij hthree D E H).val.toRingHom
  have hr : inc ≫ CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E C).toRingHom ≫
      Spec.preimage u = inc ≫ Spec.preimage u := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, originalReductionKernelRingMap_spec,
      Spec.map_comp, Spec.map_preimage]
    exact he
  exact congrArg (fun f : CommRingCat.of
    (originalKernelSubgroupInvariantAlgebra R hij hthree D E H) ⟶ CommRingCat.of K => f.hom b) hr

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroup_mem_of_point_agreement

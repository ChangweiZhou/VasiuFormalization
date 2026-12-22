import RequestProject.Vasiu.AffineTorsorGraphAlgebra
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelRingAction
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelGraphsIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The canonical ring torsor bijection for the SAME original transition,
with the literal transition-induced algebra structure. No freeness premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree FiniteGroupQuotient
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalReductionKernelTransitionSMulCommClass :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    letI := originalReductionKernelRingAction R hij hthree E
    SMulCommClass (drinfeldReductionKernel hij) D.carrier E.carrier := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  letI := originalReductionKernelRingAction R hij hthree E
  constructor
  intro C r x
  change originalReductionKernelRingMap R hij hthree E C
      ((originalPrescribedDrinfeldTransition R hij hthree D E) r * x) =
    (originalPrescribedDrinfeldTransition R hij hthree D E) r *
      originalReductionKernelRingMap R hij hthree E C x
  rw [map_mul]
  have h := congrArg (fun f => f r)
    (originalReductionKernelRingMap_transition R hij hthree E D C)
  change originalReductionKernelRingMap R hij hthree E C
    ((originalPrescribedDrinfeldTransition R hij hthree D E) r) =
      (originalPrescribedDrinfeldTransition R hij hthree D E) r at h
  rw [h]

private theorem algebraTorsor_of_graphs_over
    {B A Γ : Type} [CommRing B] [CommRing A] [Algebra B A]
    [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ B A]
    (q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B))
    (hq : q = Spec.map (CommRingCat.ofHom (algebraMap B A)))
    (l : Γ → (Spec (CommRingCat.of A) ⟶ pullback q q))
    (hf : ∀ c, l c ≫ pullback.fst _ _ = 𝟙 _)
    (hs : ∀ c, l c ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (MulSemiringAction.toAlgHom B A c).toRingHom))
    [IsIso (Sigma.desc l)] : Function.Bijective (torsorMap B A Γ) := by
  subst q
  exact torsorMap_bijective_of_graphs B A Γ l hf hs

theorem originalReductionKernel_algebraTorsor :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    letI := originalReductionKernelRingAction R hij hthree E
    letI := originalReductionKernelTransitionSMulCommClass R hij hthree D E
    Function.Bijective (torsorMap D.carrier E.carrier (drinfeldReductionKernel hij)) := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  letI := originalReductionKernelRingAction R hij hthree E
  letI := originalReductionKernelTransitionSMulCommClass R hij hthree D E
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  letI := originalReductionKernelGraphs_isIso R hij hthree D E
  apply algebraTorsor_of_graphs_over
    (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
    (originalPrescribedDrinfeldTransition_spec R hij hthree D E).symm
    (originalReductionKernelGraph R hij hthree D E)
    (originalReductionKernelGraph_fst R hij hthree D E)
  intro C
  rw [originalReductionKernelGraph_snd]
  change originalReductionKernelMap R hij hthree E C =
    Spec.map (CommRingCat.ofHom (originalReductionKernelRingMap R hij hthree E C).toRingHom)
  exact (originalReductionKernelRingMap_spec R hij hthree E C).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelTransitionSMulCommClass
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernel_algebraTorsor

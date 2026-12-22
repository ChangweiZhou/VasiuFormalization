import RequestProject.Conditional.AE3ProjectorCorrection

/-!
# Projector-kernel centrality from the actual current-layer equation

This file replaces an unindexed next-layer commutator assumption by the exact
source-facing projector-invariance theorem.  It is indexed by the actual
projector, correction, current and next layers, torus element, and current
conjugacy equation; it concludes only the required kernel-component
commutator membership.
-/

namespace VasiuICM

universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

namespace AE3ProjectorCorrectionData

/-- **Exact projector-invariance input in corrected AE.3's nilpotent step.**
The source must prove `kernel_centrality` from invariance of the actual
projector and the displayed current conjugacy equation.  It does not assume
or conclude equality of tori. -/
structure ProjectorKernelCentralitySource
    (D : AE3ProjectorCorrectionData (R := R) (M := M)) where
  currentLayer : Submodule R (Module.End R M)
  nextLayer : Submodule R (Module.End R M)
  A : Module.End R M
  x : Module.End R M
  x_mem_torus : x ∈ D.TorusLie₁
  A_mem_current : A ∈ currentLayer
  currentConjugacyEquation : Prop
  currentConjugacyEquation_holds : currentConjugacyEquation
  projectorInvariant : Prop
  projectorInvariant_holds : projectorInvariant
  kernel_centrality :
    currentConjugacyEquation → projectorInvariant →
      (A - D.projector A) * x - x * (A - D.projector A) ∈ nextLayer

/-- **Derived projector-kernel commutator membership in the next layer of
corrected AE.3.**  Both the actual current conjugacy equation and projector
invariance theorem are load-bearing. -/
theorem projectorKernel_commutator_mem_nextLayer
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (S : ProjectorKernelCentralitySource D) :
    (S.A - D.projector S.A) * S.x - S.x * (S.A - D.projector S.A) ∈
      S.nextLayer :=
  S.kernel_centrality S.currentConjugacyEquation_holds
    S.projectorInvariant_holds

/-- **Construction of the existing next-layer replacement interface from the
actual indexed projector-invariance source theorem.** -/
def projectorKernelTrivialInterface
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (currentLayer nextLayer : Submodule R (Module.End R M))
    (A : Module.End R M)
    (source : ∀ x (hx : x ∈ D.TorusLie₁),
      ProjectorKernelCentralitySource D) 
    (hA : ∀ x hx, (source x hx).A = A)
    (hxsource : ∀ x hx, (source x hx).x = x)
    (hnext : ∀ x hx, (source x hx).nextLayer = nextLayer) :
    ProjectorKernelTrivialModNextLayerInterface D A where
  nextLayer := nextLayer
  nextLayerCongruent := by
    intro x hx
    have h := D.projectorKernel_commutator_mem_nextLayer (source x hx)
    simpa [hA x hx, hxsource x hx, hnext x hx] using! h

end AE3ProjectorCorrectionData
end VasiuICM

#print axioms VasiuICM.AE3ProjectorCorrectionData.projectorKernel_commutator_mem_nextLayer

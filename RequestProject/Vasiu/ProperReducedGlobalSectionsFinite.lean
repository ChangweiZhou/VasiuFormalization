import RequestProject.Vasiu.IrreducibleProperReducedGlobalSectionsFinite
import RequestProject.Vasiu.FiniteJointlySurjectiveReducedSectionsFinite
import RequestProject.Vasiu.VanishingIdealSubschemeReduced
import RequestProject.Vasiu.NoetherianIrreducibleComponentStructure

/-! Finite original structural global sections for every proper reduced scheme
over a noetherian ring. The actual finite family of reduced irreducible
components, and the finite section module of each component, are produced.
This does not assert coherence for arbitrary sheaves or nonreduced schemes. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem properReduced_globalSections_finite
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsReduced X]
    (p : X ⟶ Spec (.of R)) [IsProper p] :
    letI := p.sectionsAlgebra ⊤; Module.Finite R Γ(X,⊤) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := {}
  apply finiteJointlySurjective_reducedTarget_globalSections_finite
    (irreducibleClosedComponentScheme X) (irreducibleClosedComponentι X) p
  · intro x
    have hx : x ∈ ⋃ Z : IrreducibleClosedComponentIndex X,
        Set.range (irreducibleClosedComponentι X Z) := by
      rw [irreducibleClosedComponents_cover]
      trivial
    exact Set.mem_iUnion.mp hx
  · intro Z
    letI : LocallyOfFinitePresentation (irreducibleClosedComponentι X Z ≫ p) :=
      (irreducibleClosedComponent_structure_properties p Z).1
    exact irreducibleProperReduced_globalSections_finite (irreducibleClosedComponentι X Z ≫ p)

end VasiuICM
#print axioms VasiuICM.properReduced_globalSections_finite

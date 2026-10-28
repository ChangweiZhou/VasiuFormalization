import RequestProject.Vasiu.NoetherianIrreducibleClosedCover
import RequestProject.Vasiu.FiniteJointlySurjectiveUniversallyClosed

/-! Properness from the actual finite closed irreducible-component family.
Properness of EACH component composite is still an explicit premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable {X S : Scheme.{u}} [NoetherianSpace X]

theorem isProper_of_actual_irreducibleComponents (p : X ⟶ S)
    [IsSeparated p] [LocallyOfFiniteType p]
    [∀ Z : IrreducibleClosedComponentIndex X,
      IsProper (irreducibleClosedComponentι X Z ≫ p)] : IsProper p := by
  apply isProper_of_finite_jointlySurjective
    (irreducibleClosedComponentScheme X) (irreducibleClosedComponentι X) p
  intro x
  have hx : x ∈ ⋃ Z : IrreducibleClosedComponentIndex X,
      Set.range (irreducibleClosedComponentι X Z) := by
    rw [irreducibleClosedComponents_cover]
    trivial
  exact Set.mem_iUnion.mp hx

end VasiuICM
#print axioms VasiuICM.isProper_of_actual_irreducibleComponents

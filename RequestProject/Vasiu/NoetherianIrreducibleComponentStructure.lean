import RequestProject.Vasiu.NoetherianIrreducibleClosedCover
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Literal structural properties of each actual closed irreducible component
of a finite-type separated scheme over a noetherian coefficient ring. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] [IsNoetherianRing D]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))
  [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

 theorem irreducibleClosedComponent_structure_properties
    (Z : IrreducibleClosedComponentIndex X) :
    LocallyOfFinitePresentation (irreducibleClosedComponentι X Z ≫ p) ∧
    QuasiCompact (irreducibleClosedComponentι X Z ≫ p) ∧
    IsSeparated (irreducibleClosedComponentι X Z ≫ p) := by
  refine ⟨?_,inferInstance,inferInstance⟩
  constructor
  intro V hV W hW hWV
  letI : IsNoetherianRing Γ(Spec (.of D),V) :=
    IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  exact RingHom.FinitePresentation.of_finiteType.mp
    ((irreducibleClosedComponentι X Z ≫ p).finiteType_appLE hV hW hWV)

end VasiuICM
#print axioms VasiuICM.irreducibleClosedComponent_structure_properties

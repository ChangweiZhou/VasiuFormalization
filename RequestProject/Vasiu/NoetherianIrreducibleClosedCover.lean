import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Topology.NoetherianSpace

/-! Actual closed irreducible component schemes of a noetherian space.
No global irreducibility assumption is made; the empty scheme is allowed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable (X : Scheme.{u})

abbrev IrreducibleClosedComponentIndex := irreducibleComponents X

noncomputable instance irreducibleClosedComponentIndex_fintype [NoetherianSpace X] :
    Fintype (IrreducibleClosedComponentIndex X) :=
  (NoetherianSpace.finite_irreducibleComponents (α := X)).fintype

def irreducibleClosedComponentIdeal (Z : IrreducibleClosedComponentIndex X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨Z.1,isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩

def irreducibleClosedComponentScheme (Z : IrreducibleClosedComponentIndex X) : Scheme :=
  (irreducibleClosedComponentIdeal X Z).subscheme

def irreducibleClosedComponentι (Z : IrreducibleClosedComponentIndex X) :
    irreducibleClosedComponentScheme X Z ⟶ X :=
  (irreducibleClosedComponentIdeal X Z).subschemeι

instance irreducibleClosedComponentι_isClosedImmersion (Z : IrreducibleClosedComponentIndex X) :
    IsClosedImmersion (irreducibleClosedComponentι X Z) := by
  dsimp only [irreducibleClosedComponentι]
  infer_instance

instance irreducibleClosedComponentScheme_irreducible (Z : IrreducibleClosedComponentIndex X) :
    IrreducibleSpace (irreducibleClosedComponentScheme X Z) := by
  change IrreducibleSpace ((irreducibleClosedComponentIdeal X Z).support : Set X)
  apply isIrreducible_iff_irreducibleSpace.mp
  simpa only [irreducibleClosedComponentIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal] using! Z.2.1

theorem irreducibleClosedComponentι_range (Z : IrreducibleClosedComponentIndex X) :
    Set.range (irreducibleClosedComponentι X Z) = Z.1 := by
  change Set.range (irreducibleClosedComponentIdeal X Z).subschemeι = Z.1
  calc
    _ = ((irreducibleClosedComponentIdeal X Z).support : Set X) :=
      (irreducibleClosedComponentIdeal X Z).range_subschemeι
    _ = Z.1 := by
      simp only [irreducibleClosedComponentIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl

theorem irreducibleClosedComponents_cover :
    (⋃ Z : IrreducibleClosedComponentIndex X, Set.range (irreducibleClosedComponentι X Z)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨⟨irreducibleComponent x,
    irreducibleComponent_mem_irreducibleComponents x⟩,?_⟩
  rw [irreducibleClosedComponentι_range]
  exact mem_irreducibleComponent

instance irreducibleClosedComponents_sigma_surjective [NoetherianSpace X] :
    Surjective (Sigma.desc (irreducibleClosedComponentι X)) :=
  Surjective.sigmaDesc_of_union_range_eq_univ (irreducibleClosedComponents_cover X)

end VasiuICM
#print axioms VasiuICM.irreducibleClosedComponentScheme_irreducible
#print axioms VasiuICM.irreducibleClosedComponentι_range
#print axioms VasiuICM.irreducibleClosedComponents_cover
#print axioms VasiuICM.irreducibleClosedComponents_sigma_surjective

import RequestProject.Concrete.FiniteGroupInvariants
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! A finite-TYPE affine chart is finite over its ACTUAL finite-group invariant
ring. No module-finiteness over the ground ring or Noetherian hypothesis is
assumed. This is only the algebraic finiteness leaf, not free-action descent. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (O A : Type*) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ A]
  [SMulCommClass Γ O A] [Algebra.FiniteType O A]

theorem moduleFinite_invariants_of_finiteType :
    Module.Finite (invariantSubalgebra O A Γ) A := by
  letI : Algebra.FiniteType (invariantSubalgebra O A Γ) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType O (invariantSubalgebra O A Γ) A
  exact Algebra.IsIntegral.finite

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.moduleFinite_invariants_of_finiteType

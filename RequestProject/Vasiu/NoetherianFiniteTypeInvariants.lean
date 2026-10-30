import RequestProject.Vasiu.FiniteTypeInvariantModuleFinite

/-! Native Artin--Tate applied to the actual invariant inclusion. The ground
Noetherian hypothesis is explicit. Its finite coefficient subalgebra is produced
by Mathlib's `exists_subalgebra_of_fg`, not supplied as data. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (O A : Type*) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ A]
  [SMulCommClass Γ O A] [Algebra.FiniteType O A] [IsNoetherianRing O]

theorem finiteType_invariants_of_noetherian :
    Algebra.FiniteType O (invariantSubalgebra O A Γ) := by
  letI : Module.Finite (invariantSubalgebra O A Γ) A :=
    moduleFinite_invariants_of_finiteType O A Γ
  exact ⟨fg_of_fg_of_fg O (invariantSubalgebra O A Γ) A
    (inferInstance : Algebra.FiniteType O A).out
    (inferInstance : Module.Finite (invariantSubalgebra O A Γ) A).1
    (algebraMap_invariantSubalgebra_injective O A Γ)⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.finiteType_invariants_of_noetherian

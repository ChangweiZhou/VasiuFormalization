import RequestProject.Vasiu.FiniteTypeInvariantModuleFinite
import RequestProject.Vasiu.SurjectiveInvariantTorsorFaithfullyFlat
import RequestProject.Vasiu.SurjectiveInvariantTorsorInjective
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-! CONDITIONAL affine cyclic-quotient algebra gate. For a finite-type algebra
with finite group action, surjectivity of its actual invariant canonical
map produces finite étaleness and faithful flatness over actual invariants.
No Noetherian hypothesis, supplied flatness, supplied tensor bijection, or
TorsorIsFormallySmooth boundary is used. Actual translation freeness still
has to PRODUCE the explicitly retained surjectivity premise. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Fintype Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
  [Algebra.FiniteType O A]

theorem finiteEtale_faithfullyFlat_of_surjective_invariant_torsorMap
    (hs : Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ)) :
    Module.Finite (invariantSubalgebra O A Γ) A ∧
      Algebra.Etale (invariantSubalgebra O A Γ) A ∧
      Module.FaithfullyFlat (invariantSubalgebra O A Γ) A := by
  classical
  letI := moduleFinite_invariants_of_finiteType O A Γ
  letI := projective_of_surjective_invariant_torsorMap O A Γ hs
  letI : Module.FinitePresentation (invariantSubalgebra O A Γ) A :=
    Module.finitePresentation_of_projective _ _
  letI : Algebra.FormallyUnramified (invariantSubalgebra O A Γ) A :=
    formallyUnramified_of_isFiniteGroupTorsor
      (bijective_of_surjective_invariant_torsorMap O A Γ hs)
  exact ⟨inferInstance,Algebra.Etale.of_formallyUnramified_of_flat,
    faithfullyFlat_of_surjective_invariant_torsorMap O A Γ hs⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.finiteEtale_faithfullyFlat_of_surjective_invariant_torsorMap

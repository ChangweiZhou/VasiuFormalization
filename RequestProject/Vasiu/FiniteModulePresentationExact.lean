import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.LeftExact

/-! A genuine finite-free presentation extracted from native finite presentation. -/
noncomputable section
namespace VasiuICM.FlatHomBaseChange
universe u
variable (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P]

theorem exists_finiteFree_exact_presentation [Module.FinitePresentation R P] :
    ∃ a b : ℕ, ∃ f : (Fin a → R) →ₗ[R] (Fin b → R),
      ∃ g : (Fin b → R) →ₗ[R] P,
        Function.Surjective g ∧ Function.Exact f g := by
  obtain ⟨b,g,hg⟩ := Module.Finite.exists_fin' R P
  letI : Module.Finite R (LinearMap.ker g) :=
    Module.Finite.of_fg (Module.FinitePresentation.fg_ker g hg)
  obtain ⟨a,r,hr⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  refine ⟨a,b,(LinearMap.ker g).subtype.comp r,g,hg,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := hr ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  · rintro ⟨y,rfl⟩
    exact (r y).property

end VasiuICM.FlatHomBaseChange
#print axioms VasiuICM.FlatHomBaseChange.exists_finiteFree_exact_presentation

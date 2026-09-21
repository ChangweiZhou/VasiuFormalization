import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# Scope of a prime-to-`p` action: deck characters versus the full Hecke action

The corrected modular production proves its `[Va3, §2.4]` equivariance clauses
against the **trivial** action on the adjoint generic object: the deck class of
the fixed level-three diagram dies in the adjoint replacement of
`[Va3, §3.2.7(2)]`, so `hequivCorrectedDerived` is proved by
`AutOver.toHom_one`.

Those are correct theorems about the action that is actually defined.  What they
are not is a proof that the defined action is the source's full prime-to-`p`
Hecke action on the all-level object.  That comparison is a separate obligation,
and this module makes it visible in the types instead of leaving it in prose.

The separation is given teeth by a theorem rather than a comment: a trivial
action provably fails `MovesSomeLevel`, whereas the source's action on a
non-constant tower satisfies it.  So an equivariance proof discharged by
`toHom_one` can never, on its own, establish the full-action clause.

## Contents (no `sorry`, no new axioms)

* `MovesSomeLevel` — the action genuinely moves the compact-open tower.
* `not_movesSomeLevel_one` — the trivial action does not.
* `IsFullPrimeToPHeckeAction` — the named comparison obligation: the action
  moves the tower *and* is compatible with the level projections.
* `IsFullPrimeToPHeckeAction.ne_one` — such an action is not the trivial one,
  so the two notions are provably distinct rather than merely differently named.
-/

noncomputable section

namespace VasiuICM
namespace HeckeActionScope

open CategoryTheory AlgebraicGeometry
open VasiuICM.FiniteLevel

universe u v

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **The action genuinely moves the compact-open tower**: some group element
moves the projection to some compact open level.

This is the minimal nontriviality any candidate for the source's prime-to-`p`
action must satisfy.  A deck character that dies in the adjoint replacement does
not satisfy it, by `not_movesSomeLevel_one`. -/
def MovesSomeLevel (ρ : HeckeAction Γ f) (D : FiniteLevelSystem ρ) : Prop :=
  ∃ (γ : Γ) (H : CompactOpenSubgroup Γ),
    (ρ γ).toHom ≫ (D H).proj ≠ (D H).proj

/-- **The trivial action moves no level.**

Consequently an equivariance clause proved by `AutOver.toHom_one` — which is how
the corrected modular production discharges its `[Va3, §2.4]` clauses on the
adjoint object — carries no information about the full prime-to-`p` action. -/
theorem not_movesSomeLevel_one (D : FiniteLevelSystem (1 : HeckeAction Γ f)) :
    ¬ MovesSomeLevel (1 : HeckeAction Γ f) D := by
  rintro ⟨γ, H, hne⟩
  refine hne ?_
  have h1 : ((1 : HeckeAction Γ f) γ).toHom = 𝟙 M := by
    rw [MonoidHom.one_apply]
    exact AutOver.toHom_one
  rw [h1, Category.id_comp]

/-- **The comparison obligation.**

Before an action may be called *the* full prime-to-`p` Hecke action of
[Va3, 3.2.3 1)], it must at least move the tower and be compatible with the
level projections in the source's sense.  This predicate names that obligation;
it is not discharged anywhere in this module, and supplying it as a field of a
production carrier would be precisely the substitution the module exists to
prevent. -/
structure IsFullPrimeToPHeckeAction (ρ : HeckeAction Γ f) (D : FiniteLevelSystem ρ) :
    Prop where
  /-- The action is not invisible on the tower. -/
  moves : MovesSomeLevel ρ D
  /-- The action is invariant on each quotient by its own level: this is the
  compatibility with the level projections that a determinant/deck character
  computation on one fixed finite object does not supply. -/
  invariant_at_level : ∀ (H : CompactOpenSubgroup Γ) (γ : Γ), γ ∈ H.toSubgroup →
    (ρ γ).toHom ≫ (D H).proj = (D H).proj

namespace IsFullPrimeToPHeckeAction

variable {ρ : HeckeAction Γ f} {D : FiniteLevelSystem ρ}

/-- **A full prime-to-`p` Hecke action is not the trivial action.**

So "the deck action satisfies the equivariance clause" and "the action is the
source's full Hecke action" are provably different statements, not two names for
one fact. -/
theorem ne_one (h : IsFullPrimeToPHeckeAction ρ D) : ρ ≠ 1 := by
  rintro rfl
  exact not_movesSomeLevel_one D h.moves

end IsFullPrimeToPHeckeAction

end HeckeActionScope
end VasiuICM

#print axioms VasiuICM.HeckeActionScope.not_movesSomeLevel_one
#print axioms VasiuICM.HeckeActionScope.IsFullPrimeToPHeckeAction.ne_one

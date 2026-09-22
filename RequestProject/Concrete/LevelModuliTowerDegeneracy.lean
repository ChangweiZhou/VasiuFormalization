import RequestProject.Concrete.LevelModuliTower

/-!
# The constant tower is a degenerate witness, and that is machine-checked

`VasiuICM.LevelModuli.trivialTower` exists only to show that
`VasiuICM.LevelModuli.PrincipalLevelTower` is inhabited, so that the universal properties
proved about it are not vacuous.  It must never be mistaken for a construction of the
modular tower of [Va3, 3.2.3 2)]: every one of its transition morphisms is an isomorphism,
so the projective limit it presents is one of its own levels and no level structure is
being remembered.

This module makes that a theorem rather than a comment, so that a later claim of the form
"a `PrincipalLevelTower` has been constructed" cannot be discharged by `trivialTower`
without the degeneracy being visible.

## Contents

* `PrincipalLevelTower.IsNondegenerate` — some transition morphism of coordinate rings is
  not an isomorphism, i.e. some refinement actually adds level structure.
* `not_isNondegenerate_trivialTower` — the constant tower fails this, for every base ring.
* `nondegenerate_still_open` is deliberately absent: no nondegenerate tower is constructed
  here.
-/

noncomputable section

namespace VasiuICM
namespace LevelModuli

open AlgebraicGeometry CategoryTheory

universe u

variable {A : Type u} [CommRing A]

namespace PrincipalLevelTower

/-- **A tower is nondegenerate when some refinement genuinely adds level structure**:
at least one transition map of coordinate rings is not an isomorphism.  For the modular
tower this is the statement that `Y(M) ⟶ Y(N)` is a nontrivial cover for some `N ∣ M`. -/
def IsNondegenerate (T : PrincipalLevelTower A) : Prop :=
  ∃ (i j : T.Index) (h : i ≤ j), ¬ IsIso (T.ringMap h)

/-- Every transition of the constant tower is the identity. -/
theorem ringMap_trivialTower {i j : (trivialTower A).Index} (h : i ≤ j) :
    (trivialTower A).ringMap h = 𝟙 ((trivialTower A).ring i) := by
  have hF : levelHom ((trivialTower A).package i) ((trivialTower A).package j)
      ((trivialTower A).forget h) = AlgHom.id A _ := by
    refine (((trivialTower A).package i).classify_unique _ (AlgHom.id A _) ?_).symm
    rfl
  rw [ringMap, hF]
  rfl

/-- **The constant tower is degenerate.**  It is a witness of inhabitation only; it
constructs no level structure. -/
theorem not_isNondegenerate_trivialTower (A : Type u) [CommRing A] :
    ¬ IsNondegenerate (trivialTower A) := by
  rintro ⟨i, j, h, hne⟩
  exact hne (ringMap_trivialTower h ▸ inferInstance)

/-- The scheme-level form: every transition morphism of the constant tower is an
isomorphism, so its projective limit carries no more information than one level. -/
theorem isIso_transition_trivialTower {i j : (trivialTower A).Index} (h : i ≤ j) :
    IsIso ((trivialTower A).transition h) := by
  rw [transition, ringMap_trivialTower h, Spec.map_id]
  exact inferInstanceAs (IsIso (𝟙 _))

end PrincipalLevelTower

end LevelModuli
end VasiuICM

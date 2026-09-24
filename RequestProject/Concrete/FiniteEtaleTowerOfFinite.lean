import RequestProject.Concrete.FiniteEtaleTower

/-!
# Building a finite étale tower with surjectivity from the projections

`VasiuICM.FiniteEtaleTower` asks for two surjectivity clauses: `toBase_surjective`
and `transition_surjective`.  External producers of such towers state their
level-forgetting results as `IsFinite π ∧ Etale π` and say nothing about surjectivity —
this is the exact shape of the FLT donor's
`CerednikDrinfeld.QM.IsFineModuli.exists_isFineModuliT_finite_etale_forget`, whose
conclusion carries a morphism `πℓ : Mℓ ⟶ M` over the arithmetic base together with
`IsFinite πℓ ∧ Etale πℓ`.

In the Shimura application the levels are the quotients `𝓜/H` of one all-level object
`𝓜`, and the projections `𝓜 → 𝓜/H` are surjective (they are pro-étale covers,
[Va3, 3.2.3 2)]).  Both surjectivity clauses are then theorems of the projections:
a transition factors the projection to the coarser level, and the structure morphism
to the base factors the projection to the base.  This module gives a constructor whose
surjectivity inputs are exactly those projections.

Surjectivity is *not* derived from connectedness.  Finite-level Shimura varieties are
not geometrically connected in general, so connectedness is not a source fact (audit
item 10 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).  The connected-base
lemma `FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite`
(`RequestProject.Conditional.FiniteEtaleSurjectivity`) remains available for genuinely
connected towers; it is not used on the Shimura production path.

See `docs/FLT_DONOR_PORT_COST_2026-09-22.md` §3 (v).
-/

noncomputable section

namespace VasiuICM
namespace ProEtale
namespace FiniteEtaleTower

open AlgebraicGeometry CategoryTheory

universe u

variable {Y : Scheme.{u}}

/-- **A finite étale tower whose surjectivity clauses come from a cone of projections.**

`Z` is the all-level object and `proj i : Z ⟶ obj i` its projections to the levels,
compatible with the transitions and with the base.  Surjectivity of the structure
morphisms follows from surjectivity of `Z ⟶ Y`, and surjectivity of the transitions from
surjectivity of the projections.  No input is a surjectivity statement about a level
morphism, and no input is a connectedness statement. -/
def ofSurjectiveCone
    (Level : Type u) (levelPreorder : Preorder Level) (levelNonempty : Nonempty Level)
    (levelDirected : @IsDirected Level levelPreorder.le)
    (obj : Level → Scheme.{u})
    (toBase : ∀ i, obj i ⟶ Y)
    (toBase_etale : ∀ i, Etale (toBase i))
    (transition : ∀ {i j : Level}, levelPreorder.le i j → (obj j ⟶ obj i))
    (transition_over : ∀ {i j : Level} (h : levelPreorder.le i j),
      transition h ≫ toBase i = toBase j)
    (transition_id : ∀ i : Level, transition (levelPreorder.le_refl i) = 𝟙 (obj i))
    (transition_comp : ∀ {i j k : Level} (hij : levelPreorder.le i j)
      (hjk : levelPreorder.le j k),
      transition hjk ≫ transition hij = transition (levelPreorder.le_trans _ _ _ hij hjk))
    (Z : Scheme.{u}) (projBase : Z ⟶ Y) [Surjective projBase]
    (proj : ∀ i, Z ⟶ obj i) (proj_surjective : ∀ i, Surjective (proj i))
    (proj_over : ∀ i, proj i ≫ toBase i = projBase)
    (proj_transition : ∀ {i j : Level} (h : levelPreorder.le i j),
      proj j ≫ transition h = proj i) :
    FiniteEtaleTower Y where
  Level := Level
  levelPreorder := levelPreorder
  levelNonempty := levelNonempty
  levelDirected := levelDirected
  obj := obj
  toBase := toBase
  toBase_etale := toBase_etale
  toBase_surjective := fun i => by
    haveI : Surjective (proj i ≫ toBase i) := by
      rw [proj_over i]
      infer_instance
    exact Surjective.of_comp (proj i) (toBase i)
  transition := fun {_ _} h => transition h
  transition_surjective := fun {i j} h => by
    haveI : Surjective (proj j ≫ transition h) := by
      rw [proj_transition h]
      exact proj_surjective i
    exact Surjective.of_comp (proj j) (transition h)
  transition_over := fun {_ _} h => transition_over h
  transition_id := transition_id
  transition_comp := fun {_ _ _} hij hjk => transition_comp hij hjk

end FiniteEtaleTower
end ProEtale
end VasiuICM

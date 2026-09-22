import RequestProject.Concrete.FiniteEtaleTower
import RequestProject.Conditional.FiniteEtaleSurjectivity

/-!
# Building a finite étale tower without proving surjectivity

`VasiuICM.FiniteEtaleTower` asks for three surjectivity clauses: `toBase_surjective`
and `transition_surjective`.  External producers of such towers state their
level-forgetting results as `IsFinite π ∧ Etale π` and say nothing about surjectivity —
this is the exact shape of the FLT donor's
`CerednikDrinfeld.QM.IsFineModuli.exists_isFineModuliT_finite_etale_forget`, whose
conclusion carries a morphism `πℓ : Mℓ ⟶ M` over the arithmetic base together with
`IsFinite πℓ ∧ Etale πℓ`.

On connected levels the surjectivity clauses are theorems, not data
(`FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite`), so this module gives a
constructor whose inputs are exactly what such a producer supplies.

See `docs/FLT_DONOR_PORT_COST_2026-09-22.md` §3 (v).
-/

noncomputable section

namespace VasiuICM
namespace ProEtale
namespace FiniteEtaleTower

open AlgebraicGeometry CategoryTheory

universe u

variable {Y : Scheme.{u}}

/-- **A finite étale tower built from finiteness and étaleness alone.**

The surjectivity of the structure morphisms and of the transitions is derived from
connectedness of the base and of each level, together with nonemptiness; no input of this
constructor is a surjectivity statement. -/
def ofFiniteEtale [PreconnectedSpace Y]
    (Level : Type u) (levelPreorder : Preorder Level) (levelNonempty : Nonempty Level)
    (levelDirected : @IsDirected Level levelPreorder.le)
    (obj : Level → Scheme.{u})
    (objNonempty : ∀ i, Nonempty (obj i))
    (objConnected : ∀ i, PreconnectedSpace (obj i))
    (toBase : ∀ i, obj i ⟶ Y)
    (toBase_etale : ∀ i, Etale (toBase i))
    (toBase_finite : ∀ i, IsFinite (toBase i))
    (transition : ∀ {i j : Level}, levelPreorder.le i j → (obj j ⟶ obj i))
    (transition_etale : ∀ {i j : Level} (h : levelPreorder.le i j), Etale (transition h))
    (transition_finite : ∀ {i j : Level} (h : levelPreorder.le i j), IsFinite (transition h))
    (transition_over : ∀ {i j : Level} (h : levelPreorder.le i j),
      transition h ≫ toBase i = toBase j)
    (transition_id : ∀ i : Level, transition (levelPreorder.le_refl i) = 𝟙 (obj i))
    (transition_comp : ∀ {i j k : Level} (hij : levelPreorder.le i j)
      (hjk : levelPreorder.le j k),
      transition hjk ≫ transition hij = transition (levelPreorder.le_trans _ _ _ hij hjk)) :
    FiniteEtaleTower Y where
  Level := Level
  levelPreorder := levelPreorder
  levelNonempty := levelNonempty
  levelDirected := levelDirected
  obj := obj
  toBase := toBase
  toBase_etale := toBase_etale
  toBase_surjective := fun i => by
    haveI := toBase_etale i
    haveI := toBase_finite i
    haveI := objNonempty i
    exact FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite (toBase i)
  transition := fun {_ _} h => transition h
  transition_surjective := fun {i j} h => by
    haveI := transition_etale h
    haveI := transition_finite h
    haveI := objNonempty j
    haveI := objConnected i
    exact FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite (transition h)
  transition_over := fun {_ _} h => transition_over h
  transition_id := transition_id
  transition_comp := fun {_ _ _} hij hjk => transition_comp hij hjk

end FiniteEtaleTower
end ProEtale
end VasiuICM

import RequestProject.Vasiu.StandardModularIntegralComponentBase
import RequestProject.Vasiu.TargetMSpine

/-!
# A genuinely nonconstant finite-étale tower over the modular integral base

GST Corollary 8.2.3 produces the finite-level quotients `M/H^(p)` of an
integral model together with étale transition morphisms, and the anti-vacuity
clause `FiniteLevelTower.IsNonconstant` demands that at least one transition
fail to be an isomorphism.  The constant tower `FiniteLevelTower.const` never
satisfies it, so it is worth knowing that the clause is satisfiable by actual
schemes and actual étale morphisms.

This module builds such a tower over the fixed modular integral base
`ℤ_(p)`, for `p ≥ 5`, out of the already constructed integral cyclotomic
extension `ℤ_(p)[X]/(X² + X + 1)`:

* `VasiuICM.StandardModularNonconstantTower.tower` — a two-level
  `FiniteLevelTower` whose single nontrivial transition is the spectrum map of
  the cyclotomic extension, which is actually finite, actually étale and
  actually surjective;
* `VasiuICM.StandardModularNonconstantTower.tower_isNonconstant` — the
  transition is *not* an isomorphism, so the tower is genuinely nonconstant.

Honest scope: the index set is a genuine two-element order, but its elements
are not yet identified with compact-open subgroups `H^(p)`, and the tower is
built over the fixed integral base rather than over a caller-selected integral
canonical model (for which no internal construction exists — see
`StandardModularBaseModelObstruction`).  So this is a nonvacuity theorem for
the tower clause, not the production's `baseTower`.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularNonconstantTower

open StandardModularIntegralComponentBase

variable (R : Type) [CommRing R] [Nontrivial R]

/-- The structure map of the cyclotomic extension is not surjective: the
adjoined root has second basis coordinate `1`, while every element of the
image has second coordinate `0`. -/
theorem algebraMap_not_surjective :
    ¬ Function.Surjective (algebraMap R (Extension R)) := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (AdjoinRoot.root (polynomial R))
  have hone : (basis R).repr (1 : Extension R) = Finsupp.single 0 1 := by
    rw [← basis_zero R, Module.Basis.repr_self]
  have hroot : (basis R).repr (AdjoinRoot.root (polynomial R)) = Finsupp.single 1 1 := by
    rw [← basis_one R, Module.Basis.repr_self]
  have hsmul : algebraMap R (Extension R) a = a • (1 : Extension R) := by
    simp [Algebra.smul_def]
  have h := congrArg (fun x => (basis R).repr x 1) ha
  rw [hsmul] at h
  simp [hone, hroot] at h

/-- A morphism of affine schemes which is an isomorphism comes from a
surjective ring map: `Spec` reflects isomorphisms. -/
theorem surjective_of_isIso_specMap {A B : CommRingCat.{0}} (f : A ⟶ B)
    (h : IsIso (Spec.map f)) : Function.Surjective f.hom := by
  haveI h1 : IsIso (Scheme.Spec.map f.op) := h
  have h2 : IsIso f.op := isIso_of_reflects_iso f.op Scheme.Spec
  haveI : IsIso f := (isIso_op_iff f).mp h2
  exact (ConcreteCategory.bijective_of_isIso f).2

variable (p : ℕ) (hp : p.Prime)

/-- **The nontrivial transition of the tower is not an isomorphism.**

If it were, the structure map of the rank-two cyclotomic extension would be
surjective. -/
theorem integralBaseMap_not_isIso : ¬ IsIso (integralBaseMap p hp) := by
  intro h
  exact algebraMap_not_surjective (IntLocalizedAt p hp)
    (surjective_of_isIso_specMap _ h)

/-- The top model of the tower: the spectrum of the integral cyclotomic
extension, over `Spec ℤ_(p)` through its actual finite étale structure map. -/
def coverModel : IntegralModelScheme (IntLocalizedAt p hp) where
  carrier := Spec (CommRingCat.of (Extension (IntLocalizedAt p hp)))
  structureMorphism := integralBaseMap p hp

/-- The two-element quotient family: the base `Spec ℤ_(p)` at the lower level
and the cyclotomic cover at the upper level. -/
def quot : Bool → IntegralModelScheme (IntLocalizedAt p hp)
  | false => IntegralModelScheme.affine (IntLocalizedAt p hp)
  | true => coverModel p hp

/-- The transition morphisms: identities within a level and the actual
cyclotomic spectrum map from the upper level to the lower one. -/
def trans : ∀ (i j : Bool), i ≤ j →
    (((quot p hp j).carrier : Scheme.{0}) ⟶ ((quot p hp i).carrier : Scheme.{0}))
  | false, false, _ => 𝟙 _
  | true, true, _ => 𝟙 _
  | false, true, _ => integralBaseMap p hp
  | true, false, h => absurd h (by decide)

/-- The projections from the top model. -/
def proj : ∀ i : Bool,
    (((coverModel p hp).carrier : Scheme.{0}) ⟶ ((quot p hp i).carrier : Scheme.{0}))
  | false => integralBaseMap p hp
  | true => 𝟙 _

/-- **A genuine two-level finite-étale tower over the modular integral
base.**  Its transitions are Mathlib's actual `Etale` morphisms; the
nontrivial one is the actual finite étale surjective spectrum map of the
integral cyclotomic extension. -/
def tower (h : 5 ≤ p) :
    FiniteLevelTower (IntLocalizedAt p hp) (coverModel p hp) where
  Level := Bool
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  quotient := quot p hp
  projection := proj p hp
  projection_over := by
    intro i
    cases i <;> simp [proj, quot, coverModel, IntegralModelScheme.affine]
  transition := fun {i j} hij => trans p hp i j hij
  transition_etale := by
    rintro (_ | _) (_ | _) hij
    · exact inferInstanceAs (Etale (𝟙 _))
    · exact integralBaseMap_etale p hp h
    · exact absurd hij (by decide)
    · exact inferInstanceAs (Etale (𝟙 _))
  transition_over := by
    rintro (_ | _) (_ | _) hij
    · simp [trans, quot, IntegralModelScheme.affine]
    · simp [trans, quot, coverModel, IntegralModelScheme.affine]
    · exact absurd hij (by decide)
    · simp [trans, quot, coverModel]
  projection_transition := by
    rintro (_ | _) (_ | _) hij
    · simp [trans, proj, quot, coverModel, IntegralModelScheme.affine]
    · simp [trans, proj, quot, coverModel, IntegralModelScheme.affine]
    · exact absurd hij (by decide)
    · simp [trans, proj, quot, coverModel]

/-- The nontrivial transition of the tower is the actual finite étale
surjective cyclotomic spectrum map. -/
theorem tower_transition_false_true (h : 5 ≤ p) :
    (tower p hp h).transition (i := false) (j := true) (Bool.false_le true) =
      integralBaseMap p hp := rfl

/-- **The tower is genuinely nonconstant**: its transition from the cover
level to the base level is not an isomorphism. -/
theorem tower_isNonconstant (h : 5 ≤ p) : (tower p hp h).IsNonconstant := by
  refine ⟨false, true, Bool.false_le true, ?_⟩
  rw [tower_transition_false_true]
  exact integralBaseMap_not_isIso p hp

/-- The nontrivial transition is actually surjective, as GST's finite-level
epimorphisms are. -/
theorem tower_transition_surjective (h : 5 ≤ p) :
    Surjective ((tower p hp h).transition (i := false) (j := true) (Bool.false_le true)) := by
  rw [tower_transition_false_true]
  exact integralBaseMap_surjective p hp

/-- The nontrivial transition is actually finite. -/
theorem tower_transition_finite (h : 5 ≤ p) :
    IsFinite ((tower p hp h).transition (i := false) (j := true) (Bool.false_le true)) := by
  rw [tower_transition_false_true]
  exact integralBaseMap_finite p hp

end StandardModularNonconstantTower
end VasiuICM

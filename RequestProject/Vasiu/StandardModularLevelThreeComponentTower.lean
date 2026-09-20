import RequestProject.Vasiu.StandardModularIntegralLevelThreeCyclotomic
import RequestProject.Vasiu.StandardModularIntegralLevelThreeProduction
import RequestProject.Vasiu.StandardModularNonconstantTower

/-!
# A genuinely nonconstant finite-level tower over the fixed integral level-three model

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §8.1 (proof of the *tame going-up
  criterion*) and the finite-level quotients `M/H^(p)` used there; in this
  repository these are packaged by the structure
  `VasiuICM.FiniteLevelTower`, whose transitions are required to be actual
  étale morphisms, together with the anti-vacuity clause
  `VasiuICM.FiniteLevelTower.IsNonconstant` (at least one transition is not an
  isomorphism).
* `Va3_src/Va3_2003.tex`, §3.2: the integral model over `Spec O_(v)` at which
  the tower is taken.

`RequestProject/Vasiu/StandardModularNonconstantTower.lean` already builds a
nonconstant tower, but over the *arithmetic base* `Spec ℤ_(p)` rather than over
the integral model that the production actually uses.  This module builds one
over the fixed integral fine level-three modular model
`StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel`
itself, out of its **connected-component (determinant) quotients**:

* level `true` is the integral cyclotomic base `Spec O_(v)[ζ₃]`, and the
  projection from the level-three model to it is the spectrum of the algebra
  map `cycMap` of
  `RequestProject/Vasiu/StandardModularIntegralLevelThreeCyclotomic.lean`,
  i.e. the map that records the value `ζ = B/(B + C)` of the `μ₃`-pairing on
  the universal level-three basis;
* level `false` is the arithmetic base `Spec O_(v)` itself, the component
  scheme at level one;
* the transition between them is the actual finite, étale (for `p ≥ 5`) and
  surjective spectrum map of `O_(v) → O_(v)[ζ₃]`, which is **not** an
  isomorphism, so the tower is genuinely nonconstant
  (`tower_isNonconstant`).

Consequently `M1Production.fixedModularTransferData` no longer needs a
caller-supplied finite-level tower: `fixedModularBaseTower` is such a tower and
`fixedModularBaseTower_isNonconstant` discharges the anti-vacuity clause.

Honest scope: the index set is a genuine two-element order and its two levels
are the connected-component quotients of the modular tower at level three and
at level one (which is what the determinant map `Sh → π₀` gives), *not* the
full lattice of prime-to-`p` compact open subgroups `H^(p)`; no claim is made
that every finite-level quotient of the modular tower is constructed here.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularLevelThreeComponentTower

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics StandardModularIntegralComponentBase
open StandardModularIntegralLevelThree StandardModularIntegralLevelThreeProduction

variable (p : ℕ) (hp : p.Prime)

/-! ## 1. The integral cyclotomic component base over the modular arithmetic base -/

/-- The structure morphism `Spec O_(v)[ζ₃] ⟶ Spec O_(v)` of the integral
cyclotomic base at the modular reflex prime.  This is the analogue over
`O_(v)` of `StandardModularIntegralComponentBase.integralBaseMap`, which is
stated over `ℤ_(p)`. -/
def componentBaseMap :
    Spec (CommRingCat.of (Extension ((basePrime p hp).localRing))) ⟶
      Spec (CommRingCat.of ((basePrime p hp).localRing)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap ((basePrime p hp).localRing) (Extension ((basePrime p hp).localRing))))

/-- The integral cyclotomic base as an integral model over `Spec O_(v)`: this
is the scheme of connected components of the fine level-three modular curve. -/
def componentModel : IntegralModelScheme ((basePrime p hp).localRing) where
  carrier := Spec (CommRingCat.of (Extension ((basePrime p hp).localRing)))
  structureMorphism := componentBaseMap p hp

/-- The component base map is actually finite. -/
theorem componentBaseMap_finite : IsFinite (componentBaseMap p hp) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The component base map is actually étale, because `3` is a unit of the
modular reflex-prime local ring once `p ≥ 5`. -/
theorem componentBaseMap_etale (five_le_p : 5 ≤ p) : Etale (componentBaseMap p hp) := by
  letI := StandardModularIntegralComponentBase.etale ((basePrime p hp).localRing)
    (three_isUnit p hp five_le_p)
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- The component base map is actually surjective. -/
theorem componentBaseMap_surjective : Surjective (componentBaseMap p hp) :=
  ((flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr
      (StandardModularIntegralComponentBase.faithfullyFlat
        ((basePrime p hp).localRing)))).2

/-- **The component base map is not an isomorphism**: otherwise the structure
map of the rank-two cyclotomic extension would be surjective. -/
theorem componentBaseMap_not_isIso : ¬ IsIso (componentBaseMap p hp) := by
  intro h
  exact StandardModularNonconstantTower.algebraMap_not_surjective
    ((basePrime p hp).localRing)
    (StandardModularNonconstantTower.surjective_of_isIso_specMap _ h)

/-! ## 2. The projection of the level-three model onto its component scheme -/

/-- **The projection of the integral fine level-three model onto its scheme of
connected components**, the spectrum of the cyclotomic algebra map
`ζ ↦ B/(B + C)`. -/
def levelThreeToComponent :
    ((modularIntegralLevelThreeModel p hp).carrier : Scheme.{0}) ⟶
      ((componentModel p hp).carrier : Scheme.{0}) :=
  Spec.map (CommRingCat.ofHom (cycMap ((basePrime p hp).localRing)).toRingHom)

/-- The projection is a morphism over `Spec O_(v)`. -/
theorem levelThreeToComponent_over :
    levelThreeToComponent p hp ≫ (componentModel p hp).structureMorphism
      = (modularIntegralLevelThreeModel p hp).structureMorphism := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (cycMap ((basePrime p hp).localRing)).commutes x

/-! ## 3. The two-level component tower -/

/-- The two-element family of finite-level quotients: the arithmetic base at
the lower level, the integral cyclotomic component base at the upper level. -/
def quot : Bool → IntegralModelScheme ((basePrime p hp).localRing)
  | false => IntegralModelScheme.affine ((basePrime p hp).localRing)
  | true => componentModel p hp

/-- The transition morphisms of the tower: identities within a level, and the
actual finite étale cyclotomic spectrum map from the upper level to the lower
one. -/
def trans : ∀ (i j : Bool), i ≤ j →
    (((quot p hp j).carrier : Scheme.{0}) ⟶ ((quot p hp i).carrier : Scheme.{0}))
  | false, false, _ => 𝟙 _
  | true, true, _ => 𝟙 _
  | false, true, _ => componentBaseMap p hp
  | true, false, h => absurd h (by decide)

/-- The projections of the level-three model onto the two levels. -/
def proj : ∀ i : Bool,
    (((modularIntegralLevelThreeModel p hp).carrier : Scheme.{0}) ⟶
      ((quot p hp i).carrier : Scheme.{0}))
  | false => (modularIntegralLevelThreeModel p hp).structureMorphism
  | true => levelThreeToComponent p hp

/-- **A genuine finite-level tower over the fixed integral fine level-three
modular model**, whose transitions are Mathlib's actual `Etale` morphisms and
whose nontrivial transition is the actual finite étale surjective spectrum map
of the integral cyclotomic extension. -/
def tower (five_le_p : 5 ≤ p) :
    FiniteLevelTower ((basePrime p hp).localRing) (modularIntegralLevelThreeModel p hp) where
  Level := Bool
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  quotient := quot p hp
  projection := proj p hp
  projection_over := by
    rintro (_ | _)
    · exact Category.comp_id _
    · exact levelThreeToComponent_over p hp
  transition := fun {i j} hij => trans p hp i j hij
  transition_etale := by
    rintro (_ | _) (_ | _) hij
    · exact inferInstanceAs (Etale (𝟙 _))
    · exact componentBaseMap_etale p hp five_le_p
    · exact absurd hij (by decide)
    · exact inferInstanceAs (Etale (𝟙 _))
  transition_over := by
    rintro (_ | _) (_ | _) hij
    · exact Category.id_comp _
    · exact Category.comp_id _
    · exact absurd hij (by decide)
    · exact Category.id_comp _
  projection_transition := by
    rintro (_ | _) (_ | _) hij
    · exact Category.comp_id _
    · exact levelThreeToComponent_over p hp
    · exact absurd hij (by decide)
    · exact Category.comp_id _

/-- The nontrivial transition of the tower is the actual cyclotomic spectrum
map. -/
theorem tower_transition_false_true (five_le_p : 5 ≤ p) :
    (tower p hp five_le_p).transition (i := false) (j := true) (Bool.false_le true)
      = componentBaseMap p hp := rfl

/-- **The tower over the fixed integral level-three model is genuinely
nonconstant**: the transition from its component level to the arithmetic base
is not an isomorphism. -/
theorem tower_isNonconstant (five_le_p : 5 ≤ p) : (tower p hp five_le_p).IsNonconstant := by
  refine ⟨false, true, Bool.false_le true, ?_⟩
  rw [tower_transition_false_true]
  exact componentBaseMap_not_isIso p hp

/-- The nontrivial transition is actually surjective, as the finite-level
epimorphisms of the source are. -/
theorem tower_transition_surjective (five_le_p : 5 ≤ p) :
    Surjective ((tower p hp five_le_p).transition (i := false) (j := true)
      (Bool.false_le true)) := by
  rw [tower_transition_false_true]
  exact componentBaseMap_surjective p hp

/-- The nontrivial transition is actually finite. -/
theorem tower_transition_finite (five_le_p : 5 ≤ p) :
    IsFinite ((tower p hp five_le_p).transition (i := false) (j := true)
      (Bool.false_le true)) := by
  rw [tower_transition_false_true]
  exact componentBaseMap_finite p hp

end StandardModularLevelThreeComponentTower
end VasiuICM

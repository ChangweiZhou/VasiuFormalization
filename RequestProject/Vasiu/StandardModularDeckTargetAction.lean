import RequestProject.Vasiu.StandardModularVa3ComponentAction
import RequestProject.Vasiu.StandardModularAdjointGenericObject

/-!
# The deck action on the actual generic target, and the component-label fallacy

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(1): the prime-to-`p` Hecke action of
  `G(𝔸_f^p)` on a Shimura variety and its integral model.
* `Va3_src/Va3_2003.tex`, §3.2.7(2)–(3): the adjoint replacement and the
  toric-part replacement.  The toric factor moves the *connected components*
  of the target Shimura variety; the `GL₂`-factor also acts *inside* a fixed
  component, and at the exact production level the determinant (Weil-pairing)
  part of that action is the deck involution of the fine level-three cover.
* `Va3_src/Va3_2003.tex`, Lemma 3.3.2 and Lemma 6.2.3: the component
  stabilizer `𝒽` and its compact open subgroup `𝒽₀`.

## Why this module exists

A previous round interpreted Va3 6.2.3's component stabilizer by replacing the
ambient group `G₂(𝔸_f^p)` by its toric factor `𝔾ₘ(𝔸_f)`, observed that the
toric class set `ℚ^× \ 𝔸_f^× / H^{tor}` is a singleton at the production level,
and concluded that the ambient action on the selected component is the
identity.  **That inference is invalid.**  A singleton set of
connected-component labels says only that every relevant Hecke element
*preserves* the chosen component; it says nothing about how that element acts
*inside* the component.

This module makes the distinction a theorem of the repository, at the actual
objects:

* `deckCoverAut` — the actual deck involution `σ` of the fine level-three
  cover (`StandardModularDeckInvolution.sigmaRingHom`), packaged as an actual
  automorphism of the actual Hodge-cover generic Shimura variety **over its
  arithmetic base**;
* `deckCoverAut_ne_one` — it is not the identity automorphism;
* `deckCoverAction` — the resulting actual action of the order-two deck group;
* `deckTargetAction`, `deckTargetAut_ne_one` — the same action transported to
  the actual toric-target generic Shimura variety through the proved
  class-set isomorphism `targetToCoverIso`;
* `componentLabelTrivial_not_autTrivial` — **the regression theorem**: at the
  exact production level the component-label action is trivial
  (`toricComponentAction_eq_one`) while the group of automorphisms of the very
  same scheme over the very same base contains an element of order two which
  is not the identity.  Triviality of the label action therefore does not
  imply triviality of the scheme action;
* `deckQuotient_proj_not_isIso` — quotienting the cover by this deck action is
  the actual cover-to-adjoint morphism, which is **not** an isomorphism
  (`StandardModularAdjointGenericObject.coverToAdjointHom_not_isIso`), in
  contrast with the rejected toric-only specialization, where the
  compact-level quotient projection was the identity.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularDeckTargetAction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularVa3ComponentAction

/-! ## 1. Homomorphisms out of the order-two group -/

/-- An element of order dividing two in a group determines an actual action of
the order-two group `ℤ/2`.  This is the deck group of a degree-two covering. -/
def twoTorsionHom {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun k := if Multiplicative.toAdd k = 0 then 1 else x
  map_one' := by simp
  map_mul' a b := by
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    have hab : Multiplicative.toAdd (a * b) =
        Multiplicative.toAdd a + Multiplicative.toAdd b := rfl
    rcases hz (Multiplicative.toAdd a) with ha | ha <;>
      rcases hz (Multiplicative.toAdd b) with hb | hb <;>
      simp [hab, ha, hb, hne, hsum, hx]

@[simp] theorem twoTorsionHom_ofAdd_one {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    twoTorsionHom x hx (Multiplicative.ofAdd (1 : ZMod 2)) = x := by
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [twoTorsionHom, hne]

/-! ## 2. The deck involution as an automorphism over the arithmetic base -/

variable (p : ℕ) (hp : p.Prime)

/-- The deck involution of the fine level-three cover is an involution of
schemes: this is `StandardModularDeckInvolution.sigmaRingHom_sigmaRingHom`. -/
theorem deckSchemeAut_comp_self :
    deckSchemeAut ≫ deckSchemeAut = 𝟙 (Spec (CommRingCat.of CoordinateRing)) := by
  rw [deckSchemeAut, ← Spec.map_comp]
  have h : CommRingCat.ofHom sigmaRingHom ≫ CommRingCat.ofHom sigmaRingHom =
      𝟙 (CommRingCat.of CoordinateRing) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => sigmaRingHom_sigmaRingHom x
  rw [h, Spec.map_id]

/-- **The deck involution is not the identity morphism of the cover.**  It
negates the invertible coordinate `C`
(`StandardModularDeckInvolution.sigmaRingHom_ne_id`). -/
theorem deckSchemeAut_ne_id :
    deckSchemeAut ≠ 𝟙 (Spec (CommRingCat.of CoordinateRing)) := by
  intro h
  apply sigmaRingHom_ne_id
  have h2 : Spec.map (CommRingCat.ofHom sigmaRingHom) =
      Spec.map (𝟙 (CommRingCat.of CoordinateRing)) := by
    rw [Spec.map_id]
    exact h
  have h3 := Spec.map_inj.mp h2
  exact congrArg CommRingCat.Hom.hom h3

/-- The deck involution is a morphism over Va3's arithmetic generic base: it is
a `ℚ`-algebra automorphism of the coordinate ring. -/
theorem deckSchemeAut_over :
    deckSchemeAut ≫ (coverGenericObject p hp).structureMorphism =
      (coverGenericObject p hp).structureMorphism := by
  show deckSchemeAut ≫
      (StandardModularFineLevelThreeScheme.scheme.hom ≫ ratToGenericBase p hp) =
    StandardModularFineLevelThreeScheme.scheme.hom ≫ ratToGenericBase p hp
  rw [← Category.assoc]
  congr 1
  show Spec.map (CommRingCat.ofHom sigmaRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)) =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => sigmaAlg.commutes r

/-- **The actual deck involution of the Hodge-cover generic Shimura variety**,
as an actual automorphism over the actual arithmetic generic base.  This is the
determinant (Weil-pairing) part of the prime-to-`p` Hecke action of [Va3,
§3.2.3(1)] at the exact production level. -/
def deckCoverAut : FiniteLevel.AutOver (coverGenericObject p hp).structureMorphism :=
  Over.isoMk
    { hom := deckSchemeAut
      inv := deckSchemeAut
      hom_inv_id := deckSchemeAut_comp_self
      inv_hom_id := deckSchemeAut_comp_self }
    (deckSchemeAut_over p hp)

@[simp] theorem deckCoverAut_toHom :
    (deckCoverAut p hp).toHom = deckSchemeAut := rfl

/-- **The deck automorphism of the cover is not the identity.** -/
theorem deckCoverAut_ne_one : deckCoverAut p hp ≠ 1 := by
  intro h
  apply deckSchemeAut_ne_id
  rw [← deckCoverAut_toHom p hp, h]
  rfl

theorem deckCoverAut_mul_self : deckCoverAut p hp * deckCoverAut p hp = 1 := by
  apply FiniteLevel.AutOver.toHom_injective
  rw [FiniteLevel.AutOver.toHom_mul, deckCoverAut_toHom, deckSchemeAut_comp_self]
  rfl

/-- **The actual order-two deck action on the Hodge-cover generic Shimura
variety.** -/
def deckCoverAction :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      (coverGenericObject p hp).structureMorphism :=
  twoTorsionHom (deckCoverAut p hp) (deckCoverAut_mul_self p hp)

@[simp] theorem deckCoverAction_generator :
    deckCoverAction p hp (Multiplicative.ofAdd (1 : ZMod 2)) = deckCoverAut p hp :=
  twoTorsionHom_ofAdd_one _ _

/-! ## 3. The same action on the toric target -/

variable (hp5 : 5 ≤ p)

/-- The class-set isomorphism, read from the cover to the toric target. -/
def coverToTargetIso : (coverGenericObject p hp).carrier ≅ (targetGenericObject p hp).carrier :=
  (targetToCoverIso p hp hp5).symm

theorem coverToTargetIso_over :
    (coverToTargetIso p hp hp5).hom ≫ (targetGenericObject p hp).structureMorphism =
      (coverGenericObject p hp).structureMorphism := by
  have h := targetToCoverHom_over p hp
  have h2 : (targetToCoverIso p hp hp5).inv ≫ (targetGenericObject p hp).structureMorphism =
      (coverGenericObject p hp).structureMorphism := by
    rw [← h, ← Category.assoc]
    rw [show (targetToCoverIso p hp hp5).inv ≫ targetToCoverHom p hp =
        𝟙 (coverGenericObject p hp).carrier from (targetToCoverIso p hp hp5).inv_hom_id,
      Category.id_comp]
  exact h2

/-- **The actual deck action on the actual toric-target generic Shimura
variety**, transported along the proved class-set isomorphism.  At the exact
production level the target is one copy of the cover, and this is the action of
the determinant part of `G₂(𝔸_f^p)` *inside* the selected connected
component. -/
def deckTargetAction :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      (targetGenericObject p hp).structureMorphism :=
  Va3GenericComponentComparison.transportAction (coverToTargetIso p hp hp5)
    (coverToTargetIso_over p hp hp5) (deckCoverAction p hp)

/-- **The transported deck automorphism of the target is not the identity.** -/
theorem deckTargetAction_generator_ne_one :
    deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro h
  refine deckCoverAut_ne_one p hp ?_
  have ht : (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2))).toHom =
      (coverToTargetIso p hp hp5).inv ≫ (deckCoverAut p hp).toHom ≫
        (coverToTargetIso p hp hp5).hom := by
    rw [← deckCoverAction_generator p hp]
    exact Va3GenericComponentComparison.transportAction_toHom _ _ _ _
  rw [h, FiniteLevel.AutOver.toHom_one] at ht
  apply FiniteLevel.AutOver.toHom_injective
  rw [FiniteLevel.AutOver.toHom_one]
  have h2 := congrArg (fun z => (coverToTargetIso p hp hp5).hom ≫ z ≫
    (coverToTargetIso p hp hp5).inv) ht
  simp only [Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.assoc, Category.id_comp,
    Category.comp_id] at h2
  exact h2.symm

/-! ## 4. The regression theorem: labels versus automorphisms -/

include hp5 in
/-- **The component-label action is trivial at the exact production level.**
This is the already proved `toricComponentAction_eq_one`: the toric class set
`ℚ^× \ 𝔸_f^× / H^{tor}` is a singleton, so there is nothing to permute. -/
theorem componentLabel_action_trivial (g : ToricIdeleGroup) :
    toricComponentAction p hp g = 1 :=
  toricComponentAction_eq_one p hp hp5 g

include hp5 in
/-- **The regression theorem of this round.**

At the exact modular production level:

* the action on the set of connected-component labels is trivial — every
  finite-adelic toric element fixes the unique component label; **and**
* the automorphism group of the very same target scheme over the very same
  arithmetic base nevertheless contains a non-identity element of order two,
  the deck involution of the fine level-three cover.

So "the component-label action is trivial" does **not** imply "the acting
element is the identity scheme automorphism".  The rejected toric-only
specialization of Va3 6.2.3's field `H` drew exactly that invalid inference. -/
theorem componentLabelTrivial_not_autTrivial :
    (∀ g : ToricIdeleGroup, toricComponentAction p hp g = 1) ∧
      ∃ gamma : FiniteLevel.AutOver (targetGenericObject p hp).structureMorphism,
        gamma ≠ 1 ∧ gamma * gamma = 1 :=
  ⟨componentLabel_action_trivial p hp hp5,
    deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)),
    deckTargetAction_generator_ne_one p hp hp5, by
      rw [← map_mul]
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
        decide
      rw [h2, map_one]⟩

/-! ## 5. The deck quotient is the adjoint object, and is not an isomorphism -/

/-- The actual cover-to-adjoint morphism is invariant under the deck action. -/
theorem coverToAdjointHom_deckAction_invariant (k : Multiplicative (ZMod 2)) :
    (deckCoverAction p hp k).toHom ≫ coverToAdjointHom = coverToAdjointHom := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (Multiplicative.toAdd k) with hk | hk
  · have hk1 : k = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using! hk
    rw [hk1, map_one]
    exact Category.id_comp _
  · have hk1 : k = Multiplicative.ofAdd (1 : ZMod 2) := by
      apply Multiplicative.toAdd.injective
      simpa using! hk
    rw [hk1, deckCoverAction_generator, deckCoverAut_toHom]
    exact coverToAdjointHom_deck_invariant

/-- **Quotienting the actual generic cover by the actual deck action is not a
formality: the projection is not an isomorphism.**

The cover-to-adjoint morphism `Spec R ⟶ Spec R^σ` coequalizes the deck action,
enjoys the quotient universal property for affine targets
(`StandardModularAdjointGenericObject.adjoint_universal_property_affine`) and
is **not** invertible.  This is the contrast with the rejected toric-only
specialization, in which the compact-level projection was the identity. -/
theorem deckQuotient_proj_not_isIso : ¬ IsIso coverToAdjointHom :=
  coverToAdjointHom_not_isIso

end StandardModularDeckTargetAction
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularDeckTargetAction.deckCoverAut_ne_one
#print axioms VasiuICM.StandardModularDeckTargetAction.deckTargetAction_generator_ne_one
#print axioms VasiuICM.StandardModularDeckTargetAction.componentLabelTrivial_not_autTrivial
#print axioms VasiuICM.StandardModularDeckTargetAction.deckQuotient_proj_not_isIso

import RequestProject.Vasiu.StandardModularVa3CorrectedCompactQuotient
import RequestProject.Vasiu.StandardModularHeckePrimeToPModel
import RequestProject.Conditional.FiniteLevelTwoStageQuotient

/-!
# The corrected level inside the full prime-to-`p` picture

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(1)–(2): the full prime-to-`p` model `𝓜`, its
  Hecke action, and its finite-level quotients `𝓜/H^p`.
* `Va3_src/Va3_2003.tex`, §3.4.5: "`𝓜/H₀` is the quotient of `𝓜/H̃₀` by the
  finite group `H₀/H̃₀`".
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact open subgroup `𝒽₀`.

## Why this module exists

The corrected compact open subgroup `H₀⁺ = ⟨K(3), δ⟩` must not be applied to a
finite-level object as if that object were Va3's full prime-to-`p` carrier.
This module exhibits the corrected quotient as the **second stage of the tower
of the full object** already encoded by
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`, whose field `levels`
supplies the first stage `𝓜 ⟶ 𝓜/H^p(3)` and whose field `levelThreeIso`
identifies `𝓜/H^p(3)` with the concrete integral level-three model.  No second
tower is created.

* `levelThreeDeckAction` — the order-two deck action of `H₀⁺/K(3)`, transported
  from the concrete level-three model to the finite level `𝓜/H^p(3)` of the
  full object;
* `isFiniteLevelQuotient_levelThreeDeckStage` — the second stage
  `𝓜/H^p(3) ⟶ (𝓜/H^p(3))/(H₀⁺/K(3))` is an actual finite-level quotient, with
  its universal property, obtained from the integral deck quotient of Round 1
  by transport along `levelThreeIso`;
* `fullCarrierCorrectedProj` — the composite
  `𝓜 ⟶ 𝓜/H^p(3) ⟶ (𝓜/H^p(3))/(H₀⁺/K(3))`, i.e. the corrected quotient of the
  **full** carrier;
* `fullCarrierCorrectedProj_invariant`,
  `fullCarrierCorrectedProj_existsUnique` — its invariance under the
  level-three level and its two-stage universal property, from
  `IsFiniteLevelQuotient.existsUnique_twoStage`;
* `fullCarrierCorrectedProj_stageOne` — the first stage really is the one
  `ModularPrimeToPICM` already encodes.

The hypothesis `h2 : IsUnit (2 : O_(v))` is the standing hypothesis of the
integral deck quotient (Round 1): the order-two quotient of the level-three
model is formed over a base in which `2` is invertible.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularVa3CorrectedFullCarrier

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularHeckePrimeToPModel
open StandardModularIntegralLevelThreeProduction
open StandardModularIntegralDeckQuotient
open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-- The base ring of the modular prime-to-`p` picture, `O_(v)`. -/
abbrev baseRing : Type := (basePrime p hp).localRing

/-- The concrete integral level-three model, as the affine model on which the
order-two deck quotient of Round 1 is constructed. -/
theorem levelThreeIso_inv_over :
    X.levelThreeIso.inv ≫ (X.levels X.levelThree).structMor =
      (modularIntegralLevelThreeModel p hp).structureMorphism := by
  rw [← X.levelThreeIso_over, Iso.inv_hom_id_assoc]

/-- **The order-two deck action on the finite level `𝓜/H^p(3)`.**

It is the integral deck action `σ : B ↦ B + C, C ↦ -C` of
`StandardModularIntegralDeckQuotient`, transported along the identification
`levelThreeIso` of the finite level of the full object with the concrete
level-three model. -/
def levelThreeDeckAction :
    HeckeAction DeckGroup (X.levels X.levelThree).structMor :=
  Va3GenericComponentComparison.transportAction X.levelThreeIso.symm
    (levelThreeIso_inv_over X) (deckSpecAction (baseRing (p := p) (hp := hp)))

theorem levelThreeDeckAction_toHom (d : DeckGroup) :
    (levelThreeDeckAction X d).toHom =
      X.levelThreeIso.hom ≫
        (deckSpecAction (baseRing (p := p) (hp := hp)) d).toHom ≫
        X.levelThreeIso.inv :=
  rfl

/-- **The second stage of the corrected tower is an actual finite-level
quotient.**

The integral deck quotient of the concrete level-three model
(`isFiniteLevelQuotient_deckQuotientProj`, Round 1) is transported along
`levelThreeIso` to a quotient of the finite level `𝓜/H^p(3)` of the full
object by the order-two group `H₀⁺/K(3)`. -/
theorem isFiniteLevelQuotient_levelThreeDeckStage
    (h2 : IsUnit (2 : baseRing (p := p) (hp := hp)))
    [Nontrivial (CoordinateRing (baseRing (p := p) (hp := hp)))] :
    IsFiniteLevelQuotient (levelThreeDeckAction X) ⊤
      (X.levelThreeIso.hom ≫ deckQuotientProj (baseRing (p := p) (hp := hp))) :=
  (isFiniteLevelQuotient_deckQuotientProj (baseRing (p := p) (hp := hp)) h2).transportIso
    X.levelThreeIso (levelThreeDeckAction X) (fun d _ => levelThreeDeckAction_toHom X d)

/-- **The corrected quotient of the full prime-to-`p` carrier**:
`𝓜 ⟶ 𝓜/H^p(3) ⟶ (𝓜/H^p(3))/(H₀⁺/K(3))`. -/
def fullCarrierCorrectedProj :
    X.model.carrier ⟶ deckQuotientScheme (baseRing (p := p) (hp := hp)) :=
  (X.levels X.levelThree).proj ≫
    (X.levelThreeIso.hom ≫ deckQuotientProj (baseRing (p := p) (hp := hp)))

/-- The first stage of the corrected tower is exactly the level-three quotient
already encoded by `ModularPrimeToPICM`. -/
theorem fullCarrierCorrectedProj_stageOne :
    fullCarrierCorrectedProj X =
      (X.levels X.levelThree).proj ≫
        (X.levelThreeIso.hom ≫ deckQuotientProj (baseRing (p := p) (hp := hp))) := rfl

/-- The corrected projection of the full carrier is invariant under the
prime-to-`p` level three, as the first stage of the tower requires. -/
theorem fullCarrierCorrectedProj_invariant :
    ∀ γ ∈ X.levelThree.toSubgroup,
      (X.action γ).toHom ≫ fullCarrierCorrectedProj X = fullCarrierCorrectedProj X :=
  (X.levels X.levelThree).isQuotient.invariant_twoStage _

/-- **The two-stage universal property of the corrected quotient of the full
carrier** ([Va3, §3.4.5]).

A morphism out of the *full* prime-to-`p` model which is invariant under the
level `H^p(3)` and whose descent to `𝓜/H^p(3)` is invariant under the order-two
deck group factors uniquely through
`𝓜 ⟶ 𝓜/H^p(3) ⟶ (𝓜/H^p(3))/(H₀⁺/K(3))`. -/
theorem fullCarrierCorrectedProj_existsUnique
    (h2 : IsUnit (2 : baseRing (p := p) (hp := hp)))
    [Nontrivial (CoordinateRing (baseRing (p := p) (hp := hp)))]
    {T : Scheme.{0}} (g : X.model.carrier ⟶ T)
    (hgH : ∀ γ ∈ X.levelThree.toSubgroup, (X.action γ).toHom ≫ g = g)
    (hgDeck : ∀ d : DeckGroup,
      (levelThreeDeckAction X d).toHom ≫
          (X.levels X.levelThree).isQuotient.desc g hgH =
        (X.levels X.levelThree).isQuotient.desc g hgH) :
    ∃! k : deckQuotientScheme (baseRing (p := p) (hp := hp)) ⟶ T,
      (X.levels X.levelThree).proj ≫
        (X.levelThreeIso.hom ≫ deckQuotientProj (baseRing (p := p) (hp := hp))) ≫ k = g :=
  (X.levels X.levelThree).isQuotient.existsUnique_twoStage
    (isFiniteLevelQuotient_levelThreeDeckStage X h2) g hgH hgDeck

end StandardModularVa3CorrectedFullCarrier

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularVa3CorrectedFullCarrier.isFiniteLevelQuotient_levelThreeDeckStage
#print axioms
  VasiuICM.StandardModularVa3CorrectedFullCarrier.fullCarrierCorrectedProj_invariant
#print axioms
  VasiuICM.StandardModularVa3CorrectedFullCarrier.fullCarrierCorrectedProj_existsUnique

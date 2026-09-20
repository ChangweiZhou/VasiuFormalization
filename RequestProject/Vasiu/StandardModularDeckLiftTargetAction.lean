import RequestProject.Vasiu.StandardModularCorrectedCompactOpen
import RequestProject.Vasiu.StandardModularVa3FullHeckeStabilizer

/-!
# The deck lift acts by the formalized deck automorphism

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(1): the prime-to-`p` Hecke action.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the component stabilizer `𝒽` and its
  compact open subgroup `𝒽₀`.

This module wires the constructed objects into the existing field `H` of
`StandardModularVa3FullHeckeStabilizer`:

* the caller parameter `chi` is instantiated by the constructed character
  `standardModularDeckCharacter`;
* `fullTargetAction_deckLift` — the deck lift `δ` acts on the level-three
  generic model by exactly the already formalized deck automorphism
  `deckTargetAction … (ofAdd 1)`, which is the transport of the involution
  `σ : B ↦ B + C, C ↦ -C`;
* `fullTargetAction_deckLift_ne_one` — that automorphism is not the identity;
* `correctedCompactOpen_le_stabilizer` — the corrected compact open subgroup
  `H₀⁺` lies inside the stabilizer of the selected connected component carried
  by the field `H`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularDeckLiftAction

open StandardModularVa3FullHecke StandardModularDeckCharacter StandardModularDeckLift
open StandardModularDeckTargetAction StandardModularCorrectedCompactOpen

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- The value of the constructed character at the deck lift is the generator of
the order-two group. -/
theorem standardModularDeckCharacter_deckLift_eq_generator :
    standardModularDeckCharacter deckLift = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h := standardModularDeckCharacter_deckLift
  have huniq : ∀ y : Multiplicative (ZMod 2), y ≠ 1 → y = Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  exact huniq _ h

/-- **The deck lift induces the already formalized deck automorphism** of the
level-three generic model. -/
theorem fullTargetAction_deckLift :
    fullTargetAction p hp hp5 standardModularDeckCharacter deckLift =
      deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [fullTargetAction_eq_deck, standardModularDeckCharacter_deckLift_eq_generator]

/-- The automorphism induced by the deck lift is not the identity. -/
theorem fullTargetAction_deckLift_ne_one :
    fullTargetAction p hp hp5 standardModularDeckCharacter deckLift ≠ 1 := by
  rw [fullTargetAction_deckLift]
  exact deckTargetAction_generator_ne_one p hp hp5

/-- Every element of the principal level-three compact open subgroup acts
trivially: this is the diagnosis of the rejected production choice. -/
theorem fullTargetAction_levelThree_eq_one (g : AmbientGroup)
    (hg : g ∈ levelThreeCompactOpen p hp hp5) :
    fullTargetAction p hp hp5 standardModularDeckCharacter g = 1 := by
  rw [fullTargetAction_eq_deck,
    standardModularDeckCharacter_eq_one_of_levelThree p hp hp5 g hg, map_one]

end StandardModularDeckLiftAction

namespace StandardModularActualProduction
namespace ActualModularProductionInput

open StandardModularVa3FullHecke StandardModularDeckCharacter StandardModularDeckLift
open StandardModularCorrectedCompactOpen

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime] {five_le_p : 5 ≤ p}
  (M : ActualModularProductionInput p hp five_le_p)

/-- **Va3 6.2.3's field `H` with the constructed character.**  No caller `chi`
is supplied: the level-three determinant character is the constructed
`standardModularDeckCharacter`. -/
def va3TargetComponentStabilizerDataHFullDeck
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    Va3TargetComponentStabilizerData M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC :=
  M.va3TargetComponentStabilizerDataHFull standardModularDeckCharacter htop hlc htd

/-- The stabilizer carried by the field `H` is the whole ambient group. -/
theorem va3HFullDeck_stabilizer
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd).stabilizer = ⊤ := rfl

/-- **The corrected compact open subgroup lies inside the actual stabilizer**
of the selected connected component. -/
theorem correctedCompactOpen_le_stabilizer
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    correctedCompactOpen p hp five_le_p ≤
      (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd).stabilizer := by
  rw [va3HFullDeck_stabilizer]
  exact le_top

end ActualModularProductionInput
end StandardModularActualProduction
end VasiuICM

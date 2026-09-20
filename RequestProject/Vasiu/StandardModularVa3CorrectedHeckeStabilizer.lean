import RequestProject.Vasiu.StandardModularDeckLiftTargetAction
import RequestProject.Vasiu.StandardModularVa3QuotientNontriviality

/-!
# Va3 6.2.3's field `H` at the corrected compact open subgroup `H₀⁺`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: *"let `𝒽` be the subgroup of
  `G₂(𝔸_f^p)` leaving invariant `𝒞`"*, and the choice of a compact open
  subgroup `𝒽₀ ⊆ 𝒽`.
* `Va3_src/Va3_2003.tex`, §3.2.3(1): the prime-to-`p` Hecke action.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement, whose residual
  order-two symmetry is the deck involution.

## What is constructed here

The previous production choice took `𝒽₀ = K(3)`, the principal level-three
compact open subgroup; that subgroup lies in the kernel of the level-three
determinant character (`standardModularDeckCharacter_eq_one_of_levelThree`),
so it removes nothing, and the field `G` was then provably impossible
(`va3GFull_isEmpty`).

This module keeps the **ambient group and the ambient action exactly as they
are** — the full prime-to-`p` Hecke group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` acting
by the class-set relabelling times the deck (determinant) part, with the
*constructed* character `standardModularDeckCharacter` — and replaces only the
compact open subgroup by the corrected one

`H₀⁺ = ⟨K(3), δ⟩`

of `StandardModularCorrectedCompactOpen`.  The toric class-set computation is
used for one thing only, exactly as before: to know which connected component
is preserved (there is only one, so the stabilizer is the whole group).  It is
*not* used to claim that the action is trivial; on the contrary:

* `va3HCorrected_deckLift_genericAction_ne_one` — the deck lift `δ`, which now
  lies in `𝒽₀`, acts on the selected component by a non-identity automorphism;
* `va3HCorrected_descendedStabilizerAction_ne_one` — and therefore also on the
  Mumford-descended integral component `C_p`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularCorrectedCompactOpen
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **Va3 Lemma 6.2.3's field `H` with the corrected compact open subgroup.**

Informal source: Va3, Lemma 6.2.3 (`𝒽`, `𝒽₀`), Lemma 3.3.2 (transitivity on
connected components) and §2.1 p. 670 (the ambient topological-group
hypotheses).

Every field except `compactOpen` is the one of
`va3TargetComponentStabilizerDataHFullDeck`, i.e.:

* `ambientGroup` is the actual full prime-to-`p` Hecke group
  `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`;
* `ambientGenericAction` is the actual full action (class-set relabelling times
  the deck part through the constructed level-three determinant character);
* `stabilizer` is the subgroup preserving the selected component, which is the
  whole group because the toric class set is a singleton — the only use of the
  class-set calculation;
* `genericAction`, `genericAction_ambient`, `component_transitive`,
  `component_cover` are the corresponding proved clauses.

Only `compactOpen` changes: it is now the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`, compact and open by
`correctedCompactOpen_isCompact` / `correctedCompactOpen_isOpen`. -/
def va3TargetComponentStabilizerDataHCorrected
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    Va3TargetComponentStabilizerData M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC :=
  { M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd with
    compactOpen :=
      compactOpenOfTop (rfl : (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd).stabilizer
          = ⊤)
        (correctedCompactOpen p hp five_le_p)
        (correctedCompactOpen_isCompact p hp five_le_p htop)
        (correctedCompactOpen_isOpen p hp five_le_p htop) }

/-- The corrected field `H` carries the full ambient group `G₂(𝔸_f)`. -/
theorem va3HCorrected_ambientGroup
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).ambientGroup =
      FullAmbientGroup := rfl

/-- The corrected field `H` carries the full ambient action of `G₂(𝔸_f)`
through the constructed level-three determinant character. -/
theorem va3HCorrected_ambientGenericAction
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).ambientGenericAction =
      M.targetFullAmbientAction standardModularDeckCharacter := rfl

/-- The stabilizer of the selected component is the whole ambient group. -/
theorem va3HCorrected_stabilizer
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer = ⊤ := rfl

/-- **The compact open subgroup of the corrected field `H` is `H₀⁺`.** -/
theorem va3HCorrected_compactOpen
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).compactOpen.toSubgroup =
      (correctedCompactOpen p hp five_le_p).comap
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer.subtype := rfl

/-- Membership in the corrected compact open subgroup, at the level of the
stabilizer. -/
theorem mem_va3HCorrected_compactOpen
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer) :
    gamma ∈ (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).compactOpen.toSubgroup ↔
      gamma.1 ∈ correctedCompactOpen p hp five_le_p := Iff.rfl

/-- **The deck lift `δ` lies in the corrected compact open subgroup**, viewed
inside the component stabilizer. -/
theorem deckLift_mem_va3HCorrected_compactOpen
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (⟨deckLift, Subgroup.mem_top deckLift⟩ :
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer) ∈
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).compactOpen.toSubgroup :=
  deckLift_mem p hp five_le_p

/-- The principal level-three subgroup is still contained in the corrected
compact open subgroup: `H₀⁺` enlarges `K(3)` by one class only. -/
theorem levelThree_le_va3HCorrected_compactOpen
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer)
    (hgamma : gamma.1 ∈ levelThreeCompactOpen p hp five_le_p) :
    gamma ∈ (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).compactOpen.toSubgroup :=
  levelThreeCompactOpen_le p hp five_le_p hgamma

/-- **The action of the corrected compact open subgroup on the selected
component is not trivial.**

The deck lift `δ ∈ 𝒽₀` acts on the selected connected component by a
non-identity automorphism.  This is the exact point on which the corrected
level differs from the rejected principal level three, whose elements all act
by the identity (`va3HFull_compactOpen_genericAction_eq_one_of_level`). -/
theorem va3HCorrected_deckLift_genericAction_ne_one
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).genericAction
        ⟨deckLift, Subgroup.mem_top deckLift⟩ ≠ 1 :=
  M.va3HFull_genericAction_ne_one standardModularDeckCharacter htop hlc htd deckLift
    standardModularDeckCharacter_deckLift

/-- **The corrected compact open subgroup acts nontrivially on the
Mumford-descended integral component `C_p`.**

The generic action of `δ` is not the identity and the extension property is
faithful, so the unique extension of `δ` to `C_p` is not the identity either.
This is the hypothesis the corrected finite-level quotient of Part B actually
quotients by. -/
theorem va3HCorrected_descendedStabilizerAction_ne_one
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)
        ⟨deckLift, Subgroup.mem_top deckLift⟩ ≠ 1 :=
  M.va3HFull_descendedStabilizerAction_ne_one K standardModularDeckCharacter htop hlc htd
    deckLift standardModularDeckCharacter_deckLift

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TargetComponentStabilizerDataHCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3HCorrected_deckLift_genericAction_ne_one
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3HCorrected_descendedStabilizerAction_ne_one

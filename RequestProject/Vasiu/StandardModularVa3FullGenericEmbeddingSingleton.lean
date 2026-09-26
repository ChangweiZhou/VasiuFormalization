import RequestProject.Vasiu.StandardModularDeckLiftTargetAction
import RequestProject.Vasiu.StandardModularVa3FullGenericEmbeddingObstruction
import RequestProject.Conditional.Va3CompactLevelSingletonEmbedding

/-!
# Va3 6.2.3's field `G` at the modular index: what remains after the deck repair

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
  compact level).
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement and its deck
  involution.

## What is settled here

`StandardModularVa3FullGenericEmbeddingObstruction` proved that the field `G`
is unobtainable while the compact-quotient projection is invertible — that is,
while the chosen compact open subgroup misses the deck class.  The corrected
level `H₀⁺ = ⟨K(3), δ⟩` of `StandardModularCorrectedCompactOpen` contains that
class, and `StandardModularCorrectedCompactQuotient` builds the actual
(genuinely nontrivial) quotient of the level-three model by it.

This module records what the field `G` still needs at the modular index, and
how little it is:

* `va3HFullDeck_orbitComponent_subsingleton` — the Hecke-translate index set of
  the rebuilt field `H` is a subsingleton, because the target generic Shimura
  variety at this index is connected;
* `va3GFullDeck_of_translate_isIso` — consequently Va3 6.2.3's field `G` holds
  as soon as the generic fibre of **one** translated compact-level morphism
  `𝒞_p/𝒽₀ ⟶ 𝓜` is invertible; the assembled coproduct plays no further role.

Combined with the obstruction theorem, the position is exactly: `G` is
equivalent, at this index, to the single statement that the generic fibre of
the corrected compact quotient maps isomorphically onto the ambient (adjoint)
model, and that statement is impossible at the old level and available only at
a level containing the deck class.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The Hecke-translate index set of the rebuilt field `H` is a
subsingleton.**

Informal source: Va3, Lemma 6.2.3 — the coproduct over the distinct ambient
Hecke translates of the selected component.  At the modular production index
the target generic Shimura variety is connected, so there is only one translate
range. -/
theorem va3HFullDeck_orbitComponent_subsingleton
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    Subsingleton (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd).OrbitComponent := by
  haveI := M.connectedSpace_targetGeneric
  exact Va3EffectiveGaloisComponentDescent.subsingleton_orbitComponent_of_connected _

/-- **Va3 6.2.3's field `G` at the modular index, from one translate.**

Informal source: Va3, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
compact level).

With the rebuilt field `H` over the full ambient group and the constructed
level-three determinant character, the Hecke-translate index collapses, so the
field `G` follows from invertibility of the generic fibre of a single
translated compact-level morphism.  This is the exact statement that the
corrected compact open subgroup — the one containing the deck class — has to
supply, and that the old level provably cannot
(`va3GFull_isEmpty_of_deck`). -/
def va3GFullDeck_of_translate_isIso
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd))
    (U : (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd).OrbitComponent)
    (hU : IsIso (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U)
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U))) :
    Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP :=
  letI := M.va3HFullDeck_orbitComponent_subsingleton htop hlc htd
  Va3EffectiveGaloisComponentDescent.va3CompactLevelGenericClosedEmbedding_of_translate_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3EffectiveGaloisComponentDescentQ K)
    (M.va3TargetComponentStabilizerDataHFullDeck htop hlc htd) R P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U hU

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3HFullDeck_orbitComponent_subsingleton
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GFullDeck_of_translate_isIso

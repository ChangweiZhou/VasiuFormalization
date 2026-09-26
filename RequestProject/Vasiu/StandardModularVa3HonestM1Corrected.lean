import RequestProject.Vasiu.StandardModularVa3DeckTorsorCovering
import RequestProject.Conditional.Va3CompactLevelEmbeddingObstruction

/-!
# The honest M1 witness at the corrected compact open subgroup

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the source package whose seventeen
  fields are assembled, at the corrected compact open subgroup
  `𝒽₀ = H₀⁺ = ⟨K(3), δ⟩`, by
  `ActualModularProductionInput.va3SourceDataProducerCorrectedFinal`.
* `Va3_src/Va3_2003.tex`, §3.2.7(3): the class-set computation behind the
  transfer output, whose nontriviality is the anti-vacuity clause of the
  transfer proposition.
* `Vasiu_integral_models_streamlined.tex`, §8: the transfer proposition, which
  consumes Lemma 6.2.3 together with the nonconstancy of the base compact-open
  tower and the nontriviality of the transfer it produces.

## What is proved here

The previous round made all seventeen fields of `Va3Lemma623SourceData`
internal at the corrected compact open subgroup
(`va3SourceDataProducerCorrectedFinal`).  This module consumes that package:

* `hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal` — the transfer
  output of the complete corrected package is **not** an isomorphism, so the
  anti-vacuity clause of the transfer proposition holds at this index with no
  further input.  This is the exact opposite of the recorded regression
  `not_hasNontrivialTransfer` for the rejected toric-only specialization of the
  fields `H`, `R`, `P`, where the compact quotient collapsed; here the
  corrected compact-quotient projection is provably not invertible
  (`va3RCorrected_proj_not_isIso`), and the obstruction theorem
  `Va3EffectiveGaloisComponentDescent.targetNormalizationCompactQuotientProjection_not_isIso`
  propagates that to the assembled projection of the target normalization onto
  the compact level.
* `honestM1WitnessCorrectedFinal` — the honest modular M1 witness at the actual
  modular production index, whose only remaining argument beyond the caller
  corrected-Hecke bundle `Y` is nonconstancy of the base compact-open tower carried
  by the production input.  Neither Va3 6.2.3's source package nor the
  nontriviality of its transfer is an argument any more.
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
open StandardModularVa3FullHecke
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)
variable (Y : Va3CorrectedHeckeInputs M)

/-- **The transfer produced by the complete corrected source package is
nontrivial.**

Informal source: Va3, Lemma 6.2.3, whose conclusion is a pro-étale cover of the
target normalization by the compact level, read against the corrected compact
open subgroup `H₀⁺ = ⟨K(3), δ⟩` of [Va3, §3.2.7(2)].

At the corrected level the compact-quotient projection `𝒞_p ⟶ 𝒞_p/H₀⁺` is
genuinely not invertible (`va3RCorrected_proj_not_isIso`: the deck class acts
nontrivially), so the assembled projection of the target normalization onto the
compact level is not invertible either.  This is exactly the anti-vacuity
clause `HasNontrivialTransfer`, and unlike the recorded regression
`not_hasNontrivialTransfer` for the rejected toric-only specialization, it now
*holds*, with no caller input. -/
theorem hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal :
    (va3SourceDataProducerCorrectedFinal M Y).HasNontrivialTransfer :=
  targetNormalizationCompactQuotientProjection_not_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3Q
    Y.va3HCorrected Y.va3RCorrected Y.va3PCorrected
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP
    (va3VFinal M Y) (va3FFinal M Y) Y.va3RCorrected_proj_not_isIso

/-- **The honest modular M1 witness at the corrected compact open subgroup.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (the transfer
proposition), fed by Va3, Lemma 6.2.3 at the corrected compact open subgroup.

Compared with the retained regression `honestM1WitnessFull`, whose arguments
were the fields `G`, `V`, the nonconstancy of the tower **and** the
nontriviality of the transfer, the only argument left here is the nonconstancy
of the base compact-open tower carried by the production input: the seventeen
fields of Va3 6.2.3 are supplied by `va3SourceDataProducerCorrectedFinal` and
the nontriviality of the transfer is the theorem
`hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal`. -/
def honestM1WitnessCorrectedFinal
    (tower_nonconstant : M.transferData.baseTower.IsNonconstant) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected M.transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  M.honestM1Witness (va3SourceDataProducerCorrectedFinal M Y) tower_nonconstant
    (hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal M Y)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrectedFinal

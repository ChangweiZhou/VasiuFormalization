import RequestProject.Vasiu.StandardModularVa3CorrectedGenericIdentification
import RequestProject.Vasiu.StandardModularVa3CorrectedHeckeEquivariance
import RequestProject.Vasiu.StandardModularVa3FullProducer
import RequestProject.Conditional.Va3Remark3215CompactLevelDerived

/-!
# The source ledger at the corrected compact open subgroup `H₀⁺`

Informal source reference: `Va3_src/Va3_2003.tex`, Lemma 6.2.3.

This module restores the fields `H`, `R`, `P`, `G` of Va3 6.2.3 to the source
ledger **at the corrected compact open subgroup** `H₀⁺ = ⟨K(3), δ⟩`, over the
full prime-to-`p` ambient group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` with its actual
Hecke action through the constructed level-three determinant character:

* `va3HCorrected` — Part A: the actual stabilizer of the selected component
  under the full action, with `compactOpen = H₀⁺`;
* `va3RCorrected` — Part B: the two-stage quotient
  `𝒞_p ⟶ 𝒞_p/K(3) ⟶ (𝒞_p/K(3))/(H₀⁺/K(3))`, *not* the trivial-action quotient;
* `va3PCorrected` — Part C: the full finite-adelic homomorphism
  `G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)`, with the explicit finite-level requirement
  `image(H₀⁺) ≤ correctedAdjointFiniteLevel`;
* `va3GCorrected` — Part D: Va3 3.2.14 at the corrected compact level, with
  **no** remaining source input: the generic identification of `𝒞_p/H₀⁺` with
  the selected component of the ambient adjoint model is the internally proved
  `isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected`.

The old principal-level implementations (`va3HFull`, `va3RFull`, `va3PFull`,
`va3SourceDataProducerFullHecke`) are retained unchanged as the regression
recording that principal level three was the wrong compact open subgroup; they
are *not* counted here.

Narrow source inputs of `Va3CorrectedHeckeInputs` — none of them a field of
Va3 6.2.3 — are: the three ambient topological-group hypotheses of [Va3, §2.1];
Va3 6.2.3's own assertions about `𝒞_p/𝒽₀` (the order-two quotient datum with
its pro-étale realization, smoothness, local finite type and
quasi-compactness); [Va3, §3.2.3(1)] for the ambient model at the corrected
adjoint level; and [Va3, §2.4] equivariance.  The field `G` consumes **no**
further input: the generic identification of Va3 3.2.14 is constructed in
`StandardModularVa3CorrectedGenericIdentification`.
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
open StandardModularDeckCharacter StandardModularDeckLift
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- **The narrow source inputs of the corrected fields `H`, `R`, `P`.**

Informal source: [Va3, Lemma 6.2.3] (the quotient `𝒞_p/𝒽₀`, its
Deligne-continuity, smoothness and finite type).

The three clauses of [Va3, §2.1] for the ambient group `G₂(𝔸_f)` are no longer
fields: they are the theorems
`StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup`,
`fullAmbientGroup_locallyCompact` and `fullAmbientGroup_totallyDisconnected`.
The ambient Hecke action of [Va3, §3.2.3(1)], its level-triviality on the
corrected adjoint finite level and the equivariance of [Va3, §2.4] are no longer
fields either: the corrected field `P` is now the argument-free
`va3PCorrectedDerived`.

None of these is a field of Va3 6.2.3.  In particular no level-three
determinant character is assumed: it is the constructed
`standardModularDeckCharacter`. -/
structure Va3CorrectedHeckeInputs (M : ActualModularProductionInput p hp five_le_p) where
  /-- [Va3, Lemma 6.2.3] and [Va3, §3.4.5]: the actual order-two quotient of
  `𝒞_p` by the deck group `H₀⁺/K(3)`, the second stage of the corrected
  tower. -/
  deckQuotient : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction M.va3K) ⊤
  /-- [Va3, Lemma 6.2.3]: Deligne-continuity of the compact-open quotient. -/
  deckRealization : ProEtale.VasiuProEtaleCoverData deckQuotient.proj
  /-- [Va3, Lemma 6.2.3]: smoothness of `𝒞_p/𝒽₀` over the target reflex ring. -/
  deckSmooth : Smooth deckQuotient.structMor
  /-- [Va3, Lemma 6.2.3]: local finite type of `𝒞_p/𝒽₀`. -/
  deckFiniteType : LocallyOfFiniteType deckQuotient.structMor
  /-- [Va3, Lemma 6.2.3]: quasi-compactness of `𝒞_p/𝒽₀`. -/
  deckQuasiCompact : QuasiCompact deckQuotient.structMor

namespace Va3CorrectedHeckeInputs

variable (Y : Va3CorrectedHeckeInputs M)

/-- **Va3 6.2.3's field `H` at the corrected compact open subgroup**: the actual
stabilizer of the selected component under the full action of `G₂(𝔸_f)`, with
`𝒽₀ = H₀⁺ = ⟨K(3), δ⟩`. -/
def va3HCorrected (_Y : Va3CorrectedHeckeInputs M) :
    Va3TargetComponentStabilizerData M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC :=
  M.va3TargetComponentStabilizerDataHCorrected
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected

/-- **Va3 6.2.3's field `R` at the corrected compact open subgroup**: the
two-stage quotient of `𝒞_p` of [Va3, §3.4.5], whose second stage is the actual
order-two deck quotient. -/
def va3RCorrected : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected :=
  M.va3TargetComponentCompactQuotientDataRCorrected M.va3K
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
    Y.deckQuotient Y.deckRealization Y.deckSmooth Y.deckFiniteType
    Y.deckQuasiCompact

/-- **Va3 6.2.3's field `P` at the corrected compact open subgroup**: the full
finite-adelic homomorphism `G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)` with the explicit ambient
finite level. -/
def va3PCorrected : Va3FiniteAdelicMapCompatibility M.transferData
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
    M.va3ComponentComparisonC Y.va3HCorrected :=
  M.va3PCorrectedDerived
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected

/-- **Va3 6.2.3's field `G` at the corrected compact open subgroup** — Va3
3.2.14 at the corrected compact level.

There is no invertibility input, no generic-identification input and no
caller-selected comparison isomorphism: the generic identification is the
internally proved
`isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected`. -/
def va3GCorrected :
    Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected
      Y.va3PCorrected (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP :=
  M.va3CompactLevelGenericClosedEmbeddingGCorrected M.va3K
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
    Y.va3RCorrected Y.va3PCorrected

/-- The corrected compact-quotient projection is **not** invertible: the field
`R` of this ledger genuinely quotients by the deck class. -/
theorem va3RCorrected_proj_not_isIso : ¬ IsIso Y.va3RCorrected.quotient.proj :=
  M.va3RCorrected_proj_not_isIso M.va3K
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
    Y.va3RCorrected

end Va3CorrectedHeckeInputs

/-- **Va3 Lemma 6.2.3's source package at the corrected compact open subgroup,
with fourteen of the seventeen fields supplied internally.**

Informal source: Va3, Lemma 6.2.3.

Supplied internally: the banked baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`,
`hp2`; the unconditional fields `K`, `Q`, `SFF` (their former narrow inputs
`hproj`, `hsurj` are now theorems); and the corrected `H`, `R`, `P`, `G` of `Y`, over the
actual ambient group `G₂(𝔸_f)` at the corrected compact open subgroup `H₀⁺`.

The field `G` is now unconditional.  Still caller fields: `T`, `F`, `V`.  They
are *not* derived from invertibility of `R.proj`, which at the corrected level
is provably false
(`va3RCorrected_proj_not_isIso`). -/
def va3SourceDataProducerCorrected 
    (Y : Va3CorrectedHeckeInputs M)
    (T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected)
    (Fpf : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected
      Y.va3PCorrected (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP
      Y.va3GCorrected
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K
        Y.va3HCorrected Y.va3RCorrected
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p)) :
    Va3Lemma623SourceData M.transferData :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    M.transferData five_le_p M.transferData_baseEP M.va3ComponentComparisonC M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected
    Y.va3PCorrected M.va3NormalFlatGenericClopenExtensionN M.va3SFF T
    Y.va3GCorrected V Fpf

/-- **Va3 Lemma 6.2.3's field `V` at the corrected compact open subgroup, with
no caller input.**

Informal source: Va3, Remark 3.2.15, as used inside the reverse direction of
Lemma 6.2.3.

The compact-level morphism is generically an open and a closed immersion by the
unconditional corrected field `G`; both sides are integral canonical models for
the target healthy-regular test class; Va3's normal-flat generic-clopen
extension theorem is the banked field `N`; and generic-fibre density is the
already proved consequence of the source extension data `A`.  Hence Remark
3.2.15 holds as a theorem
(`Va3EffectiveGaloisComponentDescent.va3Remark3215CompactLevelOpenClosed_of_icm`). -/
def va3VCorrected (Y : Va3CorrectedHeckeInputs M)
    (T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected) :
    Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected
      Y.va3PCorrected (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP
      Y.va3GCorrected
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K
        Y.va3HCorrected Y.va3RCorrected
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p) :=
  Va3EffectiveGaloisComponentDescent.va3Remark3215CompactLevelOpenClosed_of_icm
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3Q
    Y.va3HCorrected Y.va3RCorrected Y.va3PCorrected
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP
    Y.va3GCorrected M.va3NormalFlatGenericClopenExtensionN
    (M.va3Q.componentInducedCompactQuotientModel_isICM
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K
      Y.va3HCorrected Y.va3RCorrected
      M.va3NormalFlatGenericClopenExtensionN M.va3SFF T)
    (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (StandardModularVa3SourceFields.hp2 five_le_p)

/-- **Va3 Lemma 6.2.3's source package at the corrected compact open subgroup,
with fifteen of the seventeen fields supplied internally.**

Informal source: Va3, Lemma 6.2.3.

This is `va3SourceDataProducerCorrected` with its field `V` filled in by the
theorem `va3VCorrected`.  Caller fields: only `T` (the single instance of
[Va3, 3.2.3.1(6)] that the component step consumes) and `F`
([Va3, 2.9, 3.2.2 1)]: pro-finiteness of the compact-quotient projection). -/
def va3SourceDataProducerCorrectedWithV 
    (Y : Va3CorrectedHeckeInputs M)
    (T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected)
    (Fpf : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected) :
    Va3Lemma623SourceData M.transferData :=
  M.va3SourceDataProducerCorrected Y T Fpf (M.va3VCorrected Y T)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3HCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3RCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3PCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3CorrectedHeckeInputs.va3GCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3VCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerCorrectedWithV

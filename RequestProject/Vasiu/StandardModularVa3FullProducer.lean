import RequestProject.Vasiu.StandardModularVa3FullFiniteAdelicMap
import RequestProject.Vasiu.StandardModularActualProductionIndex

/-!
# Re-banking Va3 6.2.3's fields `H`, `R`, `P` over the full ambient group

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the seventeen hypotheses of the
  component step; `𝒽 ⊆ G₂(𝔸_f^p)` and its compact open subgroup `𝒽₀`, the
  quotient `𝒞_p → 𝒞_p/𝒽₀`, and the induced finite-adelic homomorphism
  `G₂(𝔸_f^p) → G(𝔸_f^p)`.
* `Va3_src/Va3_2003.tex`, §2.1, §2.4, §3.2.3(1), §3.2.7(3).

## What this module does

After the diagnosis of the toric-only specialization, the fields `H`, `R`, `P`
were withdrawn from the ledger.  They are restored here, over the **actual**
ambient group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`:

* `H := va3TargetComponentStabilizerDataHFull` — the full ambient group with
  its actual, provably nontrivial, action;
* `R := va3TargetComponentCompactQuotientDataRFull` — the quotient by the
  actual compact open subgroup of that group, legitimate by the source-level
  hypothesis `hchi` and not by any replacement of the ambient group;
* `P := va3FiniteAdelicMapCompatibilityPFull` — the actual finite-adelic
  homomorphism on the whole ambient group, whose compact-open clause is proved
  from the repository's level compatibility.

`Va3FullHeckeInputs` bundles the narrow source inputs that these three need
beyond the ones already in `Va3WiringInputs`: the level-three determinant
character `χ` of [Va3, §3.2.3(1)], the three ambient topological-group
hypotheses of [Va3, §2.1] **for the full group**, the statement that the chosen
principal level lies in `ker χ`, the level-triviality of the ambient Hecke
action, and the equivariance of the generic Shimura morphism of [Va3, §2.4].
None of them is a field of Va3 6.2.3.

`va3SourceDataProducerFullHecke` therefore supplies **13 of the 17** fields
internally — the banked baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`,
the conditional `K`, `Q`, `SFF`, and now `H`, `R`, `P` — leaving `T`, `F`, `G`
and `V` to the caller.  `T` and `F` are deliberately *not* re-derived from
`IsIso R.proj`: that derivation is the one the diagnosis rejected, and it is
available only in the branch where `χ` is trivial on `𝒽₀`.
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

/-- **The narrow source inputs of the rebuilt fields `H`, `R`, `P`.**

Informal sources: [Va3, §3.2.3(1)] (the prime-to-`p` Hecke action and its
level-three determinant character), [Va3, §2.4] (functoriality of Shimura
varieties along a map of Shimura pairs).

The three clauses of [Va3, §2.1] for the ambient group `G₂(𝔸_f)` are no longer
fields: they are the theorems
`StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup`,
`fullAmbientGroup_locallyCompact` and `fullAmbientGroup_totallyDisconnected`.

None of these is a field of Va3 6.2.3. -/
structure Va3FullHeckeInputs (M : ActualModularProductionInput p hp five_le_p) where
  /-- [Va3, §3.2.3(1)]: the level-three determinant (Weil-pairing) character of
  the prime-to-`p` Hecke group, through which the deck part of the action
  factors. -/
  chi : FullAmbientGroup →* Multiplicative (ZMod 2)
  /-- The principal prime-to-`p` level-three subgroup lies in the kernel of the
  determinant character: `g ≡ 1 (mod 3)` forces `det g ≡ 1 (mod 3)`. -/
  hchi : ∀ g ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup, chi g = 1
  /-- [Va3, §3.2.3(1)]: the ambient Hecke action of `G^ad(𝔸_f)` on the generic
  fibre of `𝓜`.  This used to be the field `baseAction` of `Va3WiringInputs`;
  it is retained here, in the regression bundle for the rejected principal
  level, because the corrected level no longer needs it
  (`va3PCorrectedDerived`). -/
  baseAction : FiniteLevel.HeckeAction
    (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
    (ICMGeometry.genericFibreStruct
      M.transferData.baseModelOverTargetPrime.structureMorphism)
  /-- [Va3, §3.2.3(1)]: the ambient integral model is a finite-level model of
  the corresponding adjoint prime-to-`p` level, so that level acts trivially on
  its generic fibre. -/
  hbaseLevel : ∀ h ∈ (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup, baseAction h = 1
  /-- [Va3, §2.4]: equivariance of the generic Shimura morphism for the actual
  finite-adelic homomorphism and the actual full ambient action. -/
  hequiv : ∀ gamma : FullAmbientGroup,
    (M.targetFullAmbientAction chi gamma).toHom ≫
        M.transferData.targetGenericToBaseChangeLift =
      M.transferData.targetGenericToBaseChangeLift ≫
        (baseAction (M.fullFiniteAdelicMap gamma)).toHom

namespace Va3FullHeckeInputs

variable (Y : Va3FullHeckeInputs M)

/-- **Va3 6.2.3's field `H` at the actual production index, over the full
ambient group** `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`. -/
def va3HFull : Va3TargetComponentStabilizerData M.transferData
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
    M.va3ComponentComparisonC :=
  M.va3TargetComponentStabilizerDataHFull Y.chi
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected

/-- **Va3 6.2.3's field `R` at the actual production index, over the full
ambient group**: the quotient of the descended component by the actual
prime-to-`p` principal level-three compact open subgroup of `G₂(𝔸_f)`. -/
def va3RFull : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull :=
  M.va3TargetComponentCompactQuotientDataRFull M.va3K Y.chi
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
    Y.hchi (M.descendedComponent_locallyOfFiniteType M.va3K) M.hqc

/-- **Va3 6.2.3's field `P` at the actual production index, over the full
ambient group**: the actual finite-adelic homomorphism
`G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)`, with no restriction to any factor. -/
def va3PFull : Va3FiniteAdelicMapCompatibility M.transferData
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
    M.va3ComponentComparisonC Y.va3HFull :=
  M.va3FiniteAdelicMapCompatibilityPFull Y.chi
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
    StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected
    Y.baseAction Y.hbaseLevel Y.hequiv

end Va3FullHeckeInputs

/-- **Va3 Lemma 6.2.3's source package at the actual modular production datum,
with thirteen of the seventeen fields supplied internally and the fields
`H`, `R`, `P` taken over the full prime-to-`p` ambient group.**

Informal source: Va3, Lemma 6.2.3.

Supplied internally: the banked baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`,
`hp2`; the unconditional fields `K`, `Q`, `SFF` (their former narrow inputs
`hproj`, `hsurj` are now theorems); and the rebuilt `H`, `R`, `P` of `Y`, over the actual
ambient group `G₂(𝔸_f)` with its actual, provably nontrivial, Hecke action.

Still caller fields: `T`, `F`, `G`, `V`.  `T` and `F` are *not* derived from
invertibility of `R.proj`; that derivation belongs to the rejected toric-only
specialization and is retained only as the regression
`va3SourceDataProducerFull`. -/
def va3SourceDataProducerFullHecke 
    (Y : Va3FullHeckeInputs M)
    (T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull)
    (Fpf : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull)
    (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull Y.va3PFull
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull Y.va3PFull
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K
        Y.va3HFull Y.va3RFull
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p)) :
    Va3Lemma623SourceData M.transferData :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    M.transferData five_le_p M.transferData_baseEP M.va3ComponentComparisonC M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HFull Y.va3RFull Y.va3PFull
    M.va3NormalFlatGenericClopenExtensionN M.va3SFF T G V Fpf

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3FullHeckeInputs.va3HFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3FullHeckeInputs.va3RFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.Va3FullHeckeInputs.va3PFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerFullHecke

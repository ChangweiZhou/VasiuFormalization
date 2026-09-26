import RequestProject.Vasiu.StandardModularVa3CorrectedFiniteAdelicMap
import RequestProject.Vasiu.StandardModularVa3FullGenericEmbeddingSingleton

/-!
# Va3 6.2.3's field `G` at the corrected compact open subgroup, and the
disappearance of the degree-two obstruction

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `G` — Va3 3.2.14 at the
  constructed compact level: the compact-level model maps into the ambient
  generic Shimura variety by an open and closed immersion.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement and its order-two
  deck symmetry.

## Part D — the field `G` at the corrected level

At the corrected compact open subgroup `H₀⁺ = ⟨K(3), δ⟩` the compact-level
object is `𝒞_p/H₀⁺`, the order-two deck quotient of the Mumford-descended
component (`va3TargetComponentCompactQuotientDataRCorrected`).  Since the
target generic Shimura variety is connected, the Hecke-translate index set is a
subsingleton (`va3HCorrected_orbitComponent_subsingleton`) and the assembled
compact-level map is, up to an isomorphism, the single translated map.  The
field `G` therefore follows from the identification of the generic fibre of
`𝒞_p/H₀⁺` with the selected component of the ambient adjoint model:

* `va3GCorrected_of_translate_isIso` — from invertibility of that single
  generic map;
* `va3GCorrected_of_isIso` — from invertibility of the assembled one;
* `va3GCorrected_generic_isOpenImmersion`,
  `va3GCorrected_generic_isClosedImmersion` — the preferred implication
  `IsIso → IsOpenImmersion ∧ IsClosedImmersion`, read off the produced field.

## Part E — the obstruction disappears

The obstruction theorem
`isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` (and its
modular instance `va3GFull_isEmpty`) needs `IsIso R.quotient.proj`.  At the
corrected level that hypothesis is **false**:

* `va3GCorrected_deck_invariant_after_quotient` — the deck automorphism becomes
  trivial after the `H₀⁺`-quotient: it is coequalized by the projection;
* `va3GCorrected_obstruction_hypothesis_fails` — the corrected projection is
  not invertible, so the hypothesis of the obstruction theorem fails;
* `va3GCorrected_not_isEmpty` — given the corrected generic identification the
  field `G` is inhabited, hence *not* empty, in explicit contrast with
  `va3GFull_isEmpty` at the principal level three;
* `va3GCorrected_generic_mono` — the resulting compact-level generic map is a
  monomorphism (injective in the categorical sense), which is exactly what the
  old degree-two comparison could not be.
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

/-! ## 1. The Hecke-translate index at the corrected level -/

/-- **The Hecke-translate index set of the corrected field `H` is a
subsingleton**, because the target generic Shimura variety at this index is
connected. -/
theorem va3HCorrected_orbitComponent_subsingleton
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    Subsingleton (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).OrbitComponent := by
  haveI := M.connectedSpace_targetGeneric
  exact Va3EffectiveGaloisComponentDescent.subsingleton_orbitComponent_of_connected _

/-! ## 2. Part D — the field `G` at the corrected level -/

/-- **Va3 6.2.3's field `G` at the corrected compact open subgroup, from the
generic identification of one translate.**

Informal source: Va3, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
compact level).

The input `hU` is the generic-fibre identification of the corrected compact
quotient `𝒞_p/H₀⁺` with the ambient adjoint component — the statement which is
*impossible* at the principal level three
(`va3GFull_isEmpty_of_deck`) and becomes available exactly once the deck class
has been quotiented out. -/
def va3GCorrected_of_translate_isIso
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (U : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).OrbitComponent)
    (hU : IsIso (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U)
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U))) :
    Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP :=
  letI := M.va3HCorrected_orbitComponent_subsingleton htop hlc htd
  Va3EffectiveGaloisComponentDescent.va3CompactLevelGenericClosedEmbedding_of_translate_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3EffectiveGaloisComponentDescentQ K)
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U hU

/-- **Va3 6.2.3's field `G` at the corrected level from the assembled generic
isomorphism** — the preferred route `IsIso → IsOpenImmersion ∧
IsClosedImmersion` of Va3 3.2.14. -/
def va3GCorrected_of_isIso
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (hiso : IsIso (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP))) :
    Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP :=
  (M.va3EffectiveGaloisComponentDescentQ K).va3CompactLevelGenericClosedEmbedding_of_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP hiso

/-- The corrected compact-level generic map is an **open immersion**. -/
theorem va3GCorrected_generic_isOpenImmersion
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP) :
    IsOpenImmersion (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)) :=
  G.generic_isOpenImmersion

/-- The corrected compact-level generic map is a **closed immersion**. -/
theorem va3GCorrected_generic_isClosedImmersion
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP) :
    IsClosedImmersion (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)) :=
  G.generic_isClosedImmersion

/-- **The corrected compact-level generic map is injective** (a monomorphism):
this is the property that the old degree-two comparison at the principal level
three could not have. -/
theorem va3GCorrected_generic_mono
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP) :
    Mono (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      ((M.va3EffectiveGaloisComponentDescentQ K).componentInducedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)) := by
  haveI := G.generic_isOpenImmersion
  infer_instance

/-! ## 3. Part E — the obstruction disappears -/

/-- **The deck automorphism becomes trivial after the `H₀⁺` quotient.**

The order-two deck automorphism of `𝒞_p` is coequalized by the corrected
compact-quotient projection: this is the invariance half of the universal
property, and it is the precise sense in which the deck class has been
quotiented out. -/
theorem va3GCorrected_deck_invariant_after_quotient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)) :
    ((M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
          (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)
          ⟨deckLift, Subgroup.mem_top deckLift⟩).toHom ≫ R.quotient.proj =
      R.quotient.proj :=
  R.quotient.isQuotient.invariant _ (M.deckLift_mem_va3HCorrected_compactOpen htop hlc htd)

/-- **The hypothesis of the degree-two obstruction fails at the corrected
level.**

`isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` — the theorem
which proved `va3GFull_isEmpty` at the principal level three — requires the
compact-quotient projection to be invertible.  At the corrected level it is
not, for *every* field `R`. -/
theorem va3GCorrected_obstruction_hypothesis_fails
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)) :
    ¬ IsIso R.quotient.proj :=
  M.va3RCorrected_proj_not_isIso K htop hlc htd R

/-- **The degree-two obstruction no longer survives**: with the corrected
generic identification the field `G` is inhabited, so — in explicit contrast
with `va3GFull_isEmpty` at the principal level three — it is not empty. -/
theorem va3GCorrected_not_isEmpty
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
    (U : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).OrbitComponent)
    (hU : IsIso (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U)
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U))) :
    ¬ IsEmpty (Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP) := by
  intro hempty
  exact hempty.elim (M.va3GCorrected_of_translate_isIso K htop hlc htd R P U hU)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_of_translate_isIso
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_generic_mono
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_deck_invariant_after_quotient
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3GCorrected_not_isEmpty

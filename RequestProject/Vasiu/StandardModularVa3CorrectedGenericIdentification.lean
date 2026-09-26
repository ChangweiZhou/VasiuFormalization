import RequestProject.Vasiu.StandardModularBoundaryDeckQuotient
import RequestProject.Vasiu.StandardModularVa3CorrectedGenericEmbedding
import RequestProject.Conditional.Va3CompactLevelGenericIsomorphism

/-!
# The abstract descended component is the concrete level-three deck quotient

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `G` — Va3 3.2.14 at the
  constructed compact level.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement and its order-two
  deck symmetry.
* `Va3_src/Va3_2003.tex`, §3.4.5: quotient by a finite group and its universal
  property.

## What is proved here

The generic identification that Va3 6.2.3's field `G` used to consume as a
caller input is *constructed*:

* `isQuotientBy_deckAmbientActionAt` — the boundary's toric-target-to-adjoint
  functoriality morphism at the modular production index is the quotient of the
  toric-target generic Shimura scheme by the order-two deck action;
* `isQuotientBy_genericFibreMap_descendedToAmbient` — transported through the
  descended generic comparison and the ambient generic identification, the
  generic fibre of the Mumford-descended ambient morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}`
  is the quotient of the generic fibre of `𝒞_p` by the order-two deck
  automorphism of `𝒞_p`;
* `isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected` — hence,
  by the uniqueness principle for quotients
  (`VasiuICM.QuotientComparison.isIso_of_quotient_of_epi`), the corrected
  compact-level generic morphism **is** an isomorphism onto the selected
  adjoint component;
* `va3CompactLevelGenericClosedEmbeddingGCorrected` — Va3 6.2.3's field `G` at
  the corrected compact open subgroup, with **no** invertibility input, **no**
  generic-identification input and **no** caller-selected comparison
  isomorphism.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open QuotientComparison
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularDeckTargetAction
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

section Ambient

variable (five_le_p : 5 ≤ p)

omit [Fact p.Prime] in
/-- **The boundary's toric-target-to-adjoint functoriality morphism is the
order-two deck quotient**, at an arbitrary presentation of the modular reflex
prime.

This is `StandardModularBoundaryDeckQuotient.isQuotientBy_finiteMapFunctoriality_hom`
with the deck action written through `deckAmbientActionAt`, which is the form in
which the corrected field `R` uses it. -/
theorem isQuotientBy_deckAmbientActionAt
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {w : ReflexPrimeDatum (boundary.reflexField (.adjoint))} (hw : w = basePrime p hp)
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.adjoint) H₁ H₂ w v₂) :
    IsQuotientBy
      (deckAmbientActionAt five_le_p G₁ H₁ w hw (Multiplicative.ofAdd (1 : ZMod 2))).toHom
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).finiteMapFunctoriality
        f).hom := by
  subst hw
  rw [deckAmbientActionAt_apply]
  exact StandardModularBoundaryDeckQuotient.isQuotientBy_finiteMapFunctoriality_hom five_le_p f

end Ambient

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- The selected generic component of the toric target is the whole target
generic Shimura variety: the target generic object is connected, so its
canonical component is included by the identity. -/
theorem targetComponent_inclusion_eq_id :
    M.va3ComponentComparisonC.targetComponentOverBase.inclusion =
      𝟙 M.transferData.targetGenericShimuraVariety.carrier := rfl

omit [Fact p.Prime] in
/-- The transfer datum's generic functoriality morphism is the boundary's
functoriality morphism for the finite quadruple map
`(G₂,X₂,H₂,v₂) ⟶ (G^{ad},X^{ad},H^{ad},v)`. -/
theorem targetGenericFunctoriality_eq :
    M.transferData.targetGenericFunctoriality =
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).finiteMapFunctoriality
        M.transferData.targetToBaseFiniteMap := rfl

/-- **The order-two deck action on the selected component is the ambient deck
action.** -/
theorem componentDeckGenericAction_toHom (d : Multiplicative (ZMod 2)) :
    (M.componentDeckGenericAction d).toHom = (M.targetDeckAmbientAction d).toHom := rfl

/-- **The generic fibre of the Mumford-descended ambient morphism is the
quotient of the generic fibre of `𝒞_p` by the order-two deck automorphism.**

This is the *abstract* side of the generic identification: the target generic
component, the descended generic comparison of `C`, `I`, `K`, `Q` and the
corrected transfer datum carry the Hodge-cover generic component, and the
composite to the ambient model coequalizes the deck involution with the
universal property of [Va3, §3.2.7(2)]. -/
theorem isQuotientBy_genericFibreMap_descendedToAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    IsQuotientBy
      (ICMGeometry.genericFibreMap
        (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))).toHom
        (FiniteLevel.AutOver.toHom_over
          (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2)))))
      (ICMGeometry.genericFibreMap
        ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K)
        ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient_over
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K)) := by
  have hfun : IsQuotientBy
      (M.targetDeckAmbientAction (Multiplicative.ofAdd (1 : ZMod 2))).toHom
      M.transferData.targetGenericFunctoriality.hom :=
    isQuotientBy_deckAmbientActionAt five_le_p
      (StandardModularVa3Arithmetic.targetPrime_eq M.transferData)
      M.transferData.targetToBaseFiniteMap
  have h2 := hfun.comp_iso
    (Va3EffectiveGaloisComponentDescent.ambientGenericIso (D := M.transferData)).symm
  have h3 := h2.iso_comp
    ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K)
  have htau : ICMGeometry.genericFibreMap
        (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))).toHom
        (FiniteLevel.AutOver.toHom_over
          (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2)))) =
      ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K).hom ≫
        (M.targetDeckAmbientAction (Multiplicative.ofAdd (1 : ZMod 2))).toHom ≫
        ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K).inv := by
    rw [descendedDeckAction, ICMGeometry.extendGenericAction_generic,
      descendedDeckGenericAction, Va3GenericComponentComparison.transportAction_toHom]
    rfl
  rw [htau]
  refine h3.congr_hom ?_
  rw [Va3EffectiveGaloisComponentDescent.genericFibreMap_descendedToAmbient_eq,
    targetComponent_inclusion_eq_id]
  exact (Category.id_comp _).symm

/-! ## The unconditional field `G` -/

/-- The selected connected component itself, as an element of the
Hecke-translate index set of the corrected field `H`.  (That index set is a
subsingleton, `va3HCorrected_orbitComponent_subsingleton`, so this is *the*
translate.) -/
def selectedOrbitComponent
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).OrbitComponent :=
  ⟨Set.range M.va3ComponentComparisonC.targetComponentOverBase.inclusion.base,
    ⟨M.va3ComponentComparisonC.targetComponentOverBase, rfl⟩⟩

/-- **The order-two deck automorphism of `𝒞_p` is coequalized by the corrected
compact-level projection** — the invariance half of [Va3, §3.4.5]. -/
theorem descendedDeckAction_generator_comp_proj
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)) :
    (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))).toHom ≫ R.quotient.proj =
      R.quotient.proj := by
  have h := M.va3GCorrected_deck_invariant_after_quotient K htop hlc htd R
  rw [M.descendedStabilizerAction_eq_deck K htop hlc htd
      ⟨deckLift, Subgroup.mem_top deckLift⟩,
    StandardModularDeckLiftAction.standardModularDeckCharacter_deckLift_eq_generator] at h
  exact h

/-- **The corrected compact-level generic morphism is an isomorphism onto the
selected adjoint component** — Va3 3.2.14 at the corrected compact level, with
no caller input.

The abstract descended component and the concrete order-two deck quotient are
identified by the uniqueness of quotients: the generic fibre of
`𝒞_p ⟶ 𝓜_{O_(v₂)}` is the deck quotient of the generic fibre of `𝒞_p`
(`isQuotientBy_genericFibreMap_descendedToAmbient`), the compact-level
projection coequalizes the same deck involution and is faithfully flat (the
Deligne-continuity clause of Va3 6.2.3), and the two comparison morphisms
produced by the two universal properties are mutually inverse. -/
theorem isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected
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
    (U : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).OrbitComponent) :
    IsIso (ICMGeometry.genericFibreMap
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U)
      ((M.va3EffectiveGaloisComponentDescentQ K).translatedCompactQuotientToAmbient_over
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
        (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP U)) :=
  (M.va3EffectiveGaloisComponentDescentQ K).isIso_genericFibreMap_translatedCompactQuotientToAmbient
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP
    (FiniteLevel.AutOver.toHom_over
      (M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2))))
    (M.descendedDeckAction_generator_comp_proj K htop hlc htd R)
    R.projection_flat R.projection_surjective
    (M.isQuotientBy_genericFibreMap_descendedToAmbient K) U

/-- **Va3 Lemma 6.2.3's field `G` at the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`, unconditionally.**

Informal source: Va3, Lemma 6.2.3, field `G` — Va3 3.2.14 at the constructed
compact level.

There is no invertibility input, no generic identification input and no
caller-selected comparison isomorphism: the generic identification is the
internally proved
`isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected`. -/
def va3CompactLevelGenericClosedEmbeddingGCorrected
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
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)) :
    Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP :=
  M.va3GCorrected_of_translate_isIso K htop hlc htd R P
    (M.selectedOrbitComponent htop hlc htd)
    (M.isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected K htop hlc htd R P
      (M.selectedOrbitComponent htop hlc htd))

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.isQuotientBy_genericFibreMap_descendedToAmbient
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.isIso_genericFibreMap_translatedCompactQuotientToAmbientCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3CompactLevelGenericClosedEmbeddingGCorrected

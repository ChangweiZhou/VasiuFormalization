import RequestProject.Vasiu.StandardModularVa3DescendedCoverIdentification
import RequestProject.Conditional.Va3CompactQuotientRealizationIndependence

/-!
# The compact quotient realized by the actual adjoint base model, and the
fields `T`, `F` of Va3 6.2.3 at the corrected compact open subgroup

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact quotient `𝒞_p ⟶ 𝒞_p/𝒽₀`
  (the field `R`), the descent of the extension property through it (the field
  `T`, an instance of [Va3, 3.2.3.1 6)]) and its pro-finiteness (the field `F`,
  [Va3, 2.9, 3.2.2 1)]).
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover morphism `ν₁ : 𝓜₁ ⟶ 𝓜`,
  integral, étale and surjective.
* `Va3_src/Va3_2003.tex`, §3.4.5: a quotient by a finite group and its
  universal property.

## What is proved here

At the actual modular production index the Mumford-descended component `𝒞_p`
is the actual Hodge-cover model and the descended morphism
`ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}` is the actual cover morphism
(`StandardModularVa3DescendedCoverIdentification`).  That morphism is:

* invariant under the whole corrected compact open subgroup `H₀⁺`
  (`Va3EffectiveGaloisComponentDescent.descendedToAmbient_compact_invariant`,
  proved by extension-property uniqueness from the generic fibre);
* integral (`descendedToAmbient_integral`), hence affine and separated;
* étale and surjective, hence flat.

Consequently, once its two graph sections cover the fibre square
`𝒞_p ×_{𝓜} 𝒞_p` — the single remaining geometric input, isolated here as
`DeckTorsorCovering` — the criterion of
`RequestProject/Conditional/TwoGraphFpqcTorsor.lean` makes `ν` a global fpqc
torsor and therefore the categorical quotient of `𝒞_p` by `H₀⁺`.  This gives a
realization `va3RBase` of Va3 6.2.3's field `R` whose quotient scheme is the
**actual adjoint base model** `𝓜_{O_(v₂)}` and whose projection is the actual
cover morphism, and then:

* `va3FBase` — the field `F` for that realization is literally integrality of
  the cover morphism;
* `va3TBase` — the field `T` for that realization is literally the already
  proved extension property of `𝓜_{O_(v₂)}`; no pro-étale descent of the
  extension property and no purity theorem is used;
* `va3TCorrected`, `va3FCorrected` — the same two fields for the realization
  `va3RCorrected` actually used by the ledger, transported along the canonical
  comparison isomorphism of quotients
  (`Va3EffectiveGaloisComponentDescent.va3CompactQuotient*_of_comparison`);
* `va3VComplete` and `va3SourceDataProducerCorrectedComplete` — Va3 6.2.3's
  source package at the corrected compact open subgroup with **all seventeen
  fields** supplied internally, the only remaining argument being the geometric
  input `DeckTorsorCovering`.

No identification of `𝒞_p` with the concrete finite level-three model is used.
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
open VasiuICM.FiniteGroupQuotient

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)
variable (Y : Va3CorrectedHeckeInputs M)

/-! ## 1. The corrected stabilizer action and the descended cover morphism -/

/-- The descended morphism `ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}` of [Va3, Lemma 6.2.3], which
at this index is the actual Hodge-cover morphism of [Va3, 6.1.2]. -/
def descendedCoverMorphism : M.va3Q.descendedComponent.carrier ⟶
    M.transferData.baseModelOverTargetPrime.carrier :=
  M.va3Q.descendedToAmbient M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K

/-- The corrected stabilizer action of `H₀⁺ ⊆ G₂(𝔸_f)` on `𝒞_p`. -/
def correctedStabilizerAction :
    FiniteLevel.HeckeAction (Y.va3HCorrected).stabilizer
      M.va3Q.descendedComponent.structureMorphism :=
  M.va3Q.descendedStabilizerAction M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K Y.va3HCorrected

/-- **Step 3, deck invariance**: the descended cover morphism is invariant under
the whole corrected compact open subgroup.

This is `descendedToAmbient_compact_invariant`: the equality holds on the
generic fibre because the generic Hodge-cover-to-adjoint morphism coequalizes
the deck involution, and extension-property uniqueness for the target integral
canonical model upgrades it integrally. -/
theorem descendedCoverMorphism_invariant :
    ∀ gamma ∈ (Y.va3HCorrected).compactOpen.toSubgroup,
      ((correctedStabilizerAction M Y) gamma).toHom ≫ (descendedCoverMorphism M) =
        (descendedCoverMorphism M) :=
  fun gamma hgamma =>
    M.va3Q.descendedToAmbient_compact_invariant M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K Y.va3HCorrected Y.va3PCorrected
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP ⟨gamma, hgamma⟩

theorem etale_descendedCoverMorphism : Etale (descendedCoverMorphism M) :=
  etale_descendedToAmbient M M.va3K

theorem surjective_descendedCoverMorphism : Surjective (descendedCoverMorphism M) :=
  surjective_descendedToAmbient M M.va3K

theorem integral_descendedCoverMorphism : IsIntegralHom (descendedCoverMorphism M) :=
  M.va3Q.descendedToAmbient_integral M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K

/-- The graph sections of the corrected action are open immersions: the
descended cover morphism is étale, hence unramified and locally of finite
type. -/
theorem isOpenImmersion_correctedGraph
    (gamma : (Y.va3HCorrected).stabilizer)
    (hgamma : gamma ∈ (Y.va3HCorrected).compactOpen.toSubgroup) :
    IsOpenImmersion (torsorGraph (descendedCoverMorphism M)
      (((correctedStabilizerAction M Y) gamma).toHom)
      (descendedCoverMorphism_invariant M Y gamma hgamma)) := by
  haveI : Etale (descendedCoverMorphism M) := etale_descendedCoverMorphism M
  haveI : IsIso (((correctedStabilizerAction M Y) gamma).toHom) := by
    rw [← FiniteLevel.AutOver.toIso_hom ((correctedStabilizerAction M Y) gamma)]
    infer_instance
  exact isOpenImmersion_torsorGraph _ _ _

/-- The graph sections of the corrected action have closed range: the descended
cover morphism is integral, hence affine, hence separated. -/
theorem isClosed_range_correctedGraph
    (gamma : (Y.va3HCorrected).stabilizer)
    (hgamma : gamma ∈ (Y.va3HCorrected).compactOpen.toSubgroup) :
    IsClosed (Set.range (torsorGraph (descendedCoverMorphism M)
      (((correctedStabilizerAction M Y) gamma).toHom)
      (descendedCoverMorphism_invariant M Y gamma hgamma)).base) := by
  haveI : IsIntegralHom (descendedCoverMorphism M) := integral_descendedCoverMorphism M
  haveI : IsAffineHom (descendedCoverMorphism M) := inferInstance
  haveI : IsSeparated (descendedCoverMorphism M) := inferInstance
  haveI : IsIso (((correctedStabilizerAction M Y) gamma).toHom) := by
    rw [← FiniteLevel.AutOver.toIso_hom ((correctedStabilizerAction M Y) gamma)]
    infer_instance
  exact isClosed_range_torsorGraph _ _ _

/-! ## 2. The one remaining geometric input -/

/-- **The remaining geometric input of the compact-quotient step**: the graph
sections of the order-two deck action cover the fibre square
`𝒞_p ×_{𝓜_{O_(v₂)}} 𝒞_p` of the descended cover morphism.

This is the torsor property of the degree-two finite étale cover
`ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}` of [Va3, 6.1.2], in the only form used below.  It is
*not* an extension-property, purity or pro-étale statement, and it does not
involve the concrete finite level-three model; the two ranges are automatically
closed (`isClosed_range_correctedGraph`) and open
(`isOpenImmersion_correctedGraph`), so the input is exactly the statement that
they exhaust the fibre square. -/
structure DeckTorsorCovering : Prop where
  graphs_cover : ∀ z : (pullback (descendedCoverMorphism M) (descendedCoverMorphism M) : Scheme.{0}),
    ∃ (gamma : (Y.va3HCorrected).stabilizer)
      (hgamma : gamma ∈ (Y.va3HCorrected).compactOpen.toSubgroup),
      z ∈ Set.range (torsorGraph (descendedCoverMorphism M)
        (((correctedStabilizerAction M Y) gamma).toHom)
        (descendedCoverMorphism_invariant M Y gamma hgamma)).base

/-- **Step 4**: the descended cover morphism is a global fpqc torsor for the
corrected compact open subgroup. -/
theorem isGlobalFpqcTorsor_descendedCoverMorphism (hcov : DeckTorsorCovering M Y) :
    IsGlobalFpqcTorsor (correctedStabilizerAction M Y)
      (Y.va3HCorrected).compactOpen.toSubgroup (descendedCoverMorphism M) := by
  haveI : IsIntegralHom (descendedCoverMorphism M) := integral_descendedCoverMorphism M
  refine isGlobalFpqcTorsor_of_graphs_cover _ _ _
    (descendedCoverMorphism_invariant M Y) inferInstance ?_
    (surjective_descendedCoverMorphism M)
    (fun gamma hgamma => isOpenImmersion_correctedGraph M Y gamma hgamma)
    (fun z => hcov.graphs_cover z)
  haveI : Etale (descendedCoverMorphism M) := etale_descendedCoverMorphism M
  infer_instance

/-- **Step 4, the exact deck quotient theorem**: the descended cover morphism
`ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}` exhibits the actual adjoint base model as the quotient
`𝒞_p/H₀⁺`, with the universal property against all scheme targets. -/
theorem isFiniteLevelQuotient_descendedCoverMorphism (hcov : DeckTorsorCovering M Y) :
    FiniteLevel.IsFiniteLevelQuotient (correctedStabilizerAction M Y)
      (Y.va3HCorrected).compactOpen.toSubgroup (descendedCoverMorphism M) :=
  isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (isGlobalFpqcTorsor_descendedCoverMorphism M Y hcov)

/-- The compact quotient of `𝒞_p` realized by the actual adjoint base model. -/
def baseModelQuotient (hcov : DeckTorsorCovering M Y) :
    FiniteLevel.FiniteLevelQuotient (correctedStabilizerAction M Y)
      (Y.va3HCorrected).compactOpen.toSubgroup where
  Q := M.transferData.baseModelOverTargetPrime.carrier
  proj := (descendedCoverMorphism M)
  isQuotient := isFiniteLevelQuotient_descendedCoverMorphism M Y hcov

/-- Its structure morphism over the target reflex ring is the structure
morphism of the actual adjoint base model. -/
theorem baseModelQuotient_structMor (hcov : DeckTorsorCovering M Y) :
    (baseModelQuotient M Y hcov).structMor =
      M.transferData.baseModelOverTargetPrime.structureMorphism := by
  refine (baseModelQuotient M Y hcov).isQuotient.hom_ext ?_
  rw [FiniteLevel.FiniteLevelQuotient.proj_structMor]
  exact (M.va3Q.descendedToAmbient_over M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K).symm

/-! ## 3. The realization `R` with target the actual base model -/

/-- **Step 5**: Va3 6.2.3's field `R` at the corrected compact open subgroup,
realized with the **actual adjoint base model** `𝓜_{O_(v₂)}` as the quotient
scheme and the actual Hodge-cover morphism as the projection.

The pro-étale realization is the one of [Va3, 6.1.2]: the projection is étale
and surjective.  Smoothness, local finite type and quasi-compactness are those
of the realization `va3RCorrected` already in the ledger, transported along the
canonical comparison isomorphism of quotients by the same level. -/
def va3RBase (hcov : DeckTorsorCovering M Y) :
    Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected where
  quotient := baseModelQuotient M Y hcov
  realization := Classical.choice (descendedToAmbient_isVasiuProEtaleCover M M.va3K)
  quotient_smooth := by
    have hΦ := FiniteLevel.FiniteLevelQuotient.structMor_of_comparison
      Y.va3RCorrected.quotient (baseModelQuotient M Y hcov)
      (FiniteLevel.FiniteLevelQuotient.comparisonIso Y.va3RCorrected.quotient
        (baseModelQuotient M Y hcov))
      (FiniteLevel.FiniteLevelQuotient.proj_comparison _ _)
    haveI : Smooth Y.va3RCorrected.quotient.structMor := Y.va3RCorrected.quotient_smooth
    have h : (baseModelQuotient M Y hcov).structMor =
        (FiniteLevel.FiniteLevelQuotient.comparisonIso Y.va3RCorrected.quotient
          (baseModelQuotient M Y hcov)).inv ≫ Y.va3RCorrected.quotient.structMor := by
      rw [← hΦ, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  quotient_locallyOfFiniteType := by
    have hΦ := FiniteLevel.FiniteLevelQuotient.structMor_of_comparison
      Y.va3RCorrected.quotient (baseModelQuotient M Y hcov)
      (FiniteLevel.FiniteLevelQuotient.comparisonIso Y.va3RCorrected.quotient
        (baseModelQuotient M Y hcov))
      (FiniteLevel.FiniteLevelQuotient.proj_comparison _ _)
    haveI : LocallyOfFiniteType Y.va3RCorrected.quotient.structMor :=
      Y.va3RCorrected.quotient_locallyOfFiniteType
    have h : (baseModelQuotient M Y hcov).structMor =
        (FiniteLevel.FiniteLevelQuotient.comparisonIso Y.va3RCorrected.quotient
          (baseModelQuotient M Y hcov)).inv ≫ Y.va3RCorrected.quotient.structMor := by
      rw [← hΦ, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  quotient_quasiCompact := by
    have hΦ := FiniteLevel.FiniteLevelQuotient.structMor_of_comparison
      Y.va3RCorrected.quotient (baseModelQuotient M Y hcov)
      (FiniteLevel.FiniteLevelQuotient.comparisonIso Y.va3RCorrected.quotient
        (baseModelQuotient M Y hcov))
      (FiniteLevel.FiniteLevelQuotient.proj_comparison _ _)
    haveI : QuasiCompact Y.va3RCorrected.quotient.structMor :=
      Y.va3RCorrected.quotient_quasiCompact
    have h : (baseModelQuotient M Y hcov).structMor =
        (FiniteLevel.FiniteLevelQuotient.comparisonIso Y.va3RCorrected.quotient
          (baseModelQuotient M Y hcov)).inv ≫ Y.va3RCorrected.quotient.structMor := by
      rw [← hΦ, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance

/-! ## 4. The fields `F` and `T` -/

/-- **Step 6**: Va3 6.2.3's field `F` for the base-model realization is
literally integrality of the actual Hodge-cover morphism of [Va3, 6.1.2]. -/
def va3FBase (hcov : DeckTorsorCovering M Y) :
    Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected (va3RBase M Y hcov) :=
  ⟨integral_descendedCoverMorphism M⟩

/-- **Step 7**: Va3 6.2.3's field `T` for the base-model realization is
literally the already proved extension property of the actual adjoint base
model `𝓜_{O_(v₂)}`.

The premise — the extension property of the composite `𝒞_p ⟶ Spec O_(v₂)` — is
accepted and not used: the quotient of this realization *is* the ambient model,
whose extension property is
`CorrectedPreabelianTransferData.baseModelOverTargetPrime_extensionProperty`.
In particular the general pro-étale invariance statement of
[Va3, 3.2.3.1 6)] is not needed at this index, and no purity theorem is
invoked. -/
def va3TBase (hcov : DeckTorsorCovering M Y) :
    Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected (va3RBase M Y hcov) := by
  refine ⟨fun _ => ?_⟩
  show ICMGeometry.HasExtensionProperty _ (baseModelQuotient M Y hcov).structMor
  rw [baseModelQuotient_structMor M Y hcov]
  exact M.transferData.baseModelOverTargetPrime_extensionProperty
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP

/-- **Va3 6.2.3's field `F` at the corrected compact open subgroup**, for the
realization `va3RCorrected` actually used by the ledger: transported from the
base-model realization along the canonical comparison isomorphism. -/
def va3FCorrected (hcov : DeckTorsorCovering M Y) :
    Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected :=
  va3CompactQuotientProFinite_of_comparison (va3RBase M Y hcov) Y.va3RCorrected
    (va3FBase M Y hcov)

/-- **Va3 6.2.3's field `T` at the corrected compact open subgroup**, for the
realization `va3RCorrected` actually used by the ledger: transported from the
base-model realization along the canonical comparison isomorphism. -/
def va3TCorrected (hcov : DeckTorsorCovering M Y) :
    Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q Y.va3HCorrected Y.va3RCorrected :=
  va3CompactQuotientExtensionPropertyDescent_of_comparison (va3RBase M Y hcov)
    Y.va3RCorrected (va3TBase M Y hcov)

/-! ## 5. The complete source package -/

/-- **Step 8**: Va3 6.2.3's field `V` at the corrected compact open subgroup,
with no caller field: the field `T` is now internal. -/
def va3VComplete (hcov : DeckTorsorCovering M Y) :=
  va3VCorrected M Y (va3TCorrected M Y hcov)

/-- **Va3 Lemma 6.2.3's source package at the corrected compact open subgroup
`H₀⁺`, with all seventeen fields supplied internally.**

Informal source: Va3, Lemma 6.2.3.

Compared with `va3SourceDataProducerCorrectedWithV`, whose two remaining
explicit source fields were `T` and `F`, both are now theorems: they are proved
for the realization of the compact quotient by the actual adjoint base model
and transported to the ledger's realization.  The only remaining argument
beyond the corrected-Hecke bundle `Y` is the geometric input
`DeckTorsorCovering`,
which is not a field of Va3 6.2.3. -/
def va3SourceDataProducerCorrectedComplete (hcov : DeckTorsorCovering M Y) :
    Va3Lemma623SourceData M.transferData :=
  va3SourceDataProducerCorrectedWithV M Y (va3TCorrected M Y hcov)
    (va3FCorrected M Y hcov)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.isFiniteLevelQuotient_descendedCoverMorphism
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerCorrectedComplete

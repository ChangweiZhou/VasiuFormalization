import RequestProject.Vasiu.StandardModularVa3HonestM1Corrected
import RequestProject.Foundations.QuasiCompactRightCancel
import RequestProject.Vasiu.StandardModularAdelicTopologicalGroup

/-!
# The order-two quotient `𝒞_p ⟶ 𝒞_p/𝒽₀` of Va3 6.2.3 is a theorem

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the quotient of the Mumford-descended
  component `𝒞_p` by the compact open subgroup `𝒽₀`, its Deligne-continuity
  (pro-étale cover), its smoothness, its local finite type and its
  quasi-compactness over the target reflex ring.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover morphism `ν₁ : 𝓜₁ ⟶ 𝓜`, which
  at the actual modular production index *is* the descended morphism
  `ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}`: integral, étale and surjective.
* `Va3_src/Va3_2003.tex`, §3.4.5: the quotient by the finite group
  `H₀⁺/K(3) ≃ ℤ/2` and its universal property.

## What is proved here

The bundle `Va3CorrectedHeckeInputs` of caller inputs at the corrected compact
open subgroup `H₀⁺ = ⟨K(3), δ⟩` still carried **five** clauses that Va3 6.2.3
asserts about `𝒞_p/𝒽₀`: the order-two quotient datum itself, its pro-étale
realization, its smoothness, its local finite type and its quasi-compactness.
All five are theorems at this index:

* `descendedCoverMorphism_deck_invariant` — the descended cover morphism is
  invariant under the order-two deck action, because that action is the
  stabilizer action read through the level-three determinant character
  (`descendedStabilizerAction_eq_deck`) and the stabilizer action preserves the
  morphism (`descendedToAmbient_compact_invariant`);
* `deckGraphsCover` — the two graph sections of the deck action cover the fibre
  square `𝒞_p ×_𝓜 𝒞_p`, by the same generic-fibre reduction as
  `deckTorsorCovering`;
* `isFiniteLevelQuotient_descendedCoverMorphism_deck`, `deckQuotientDerived` —
  hence `ν` is a global fpqc `ℤ/2`-torsor and exhibits the actual adjoint base
  model as `𝒞_p/𝒽₀`, with the universal property against all scheme targets;
* `deckQuotientDerived_structMor`, `deckQuotientDerived_smooth`,
  `deckQuotientDerived_locallyOfFiniteType`,
  `deckQuotientDerived_quasiCompact` — its structure morphism is that of the
  ambient model, hence smooth (so locally of finite type) and, by right
  cancellation of quasi-compactness along the surjection `ν`
  (`VasiuICM.quasiCompact_of_surjective_comp`), quasi-compact;
* `correctedHeckeInputsDerived` — consequently the whole bundle
  `Va3CorrectedHeckeInputs` is internal: the three clauses of [Va3, §2.1] are
  the theorems `htopFullDerived`, `hlcFullDerived`, `htdFullDerived`, and the
  former reduced bundle `Va3CorrectedHeckeCore` (which carried [Va3, §3.2.3(1)]
  level-triviality and [Va3, §2.4] equivariance) has been **deleted**: both of
  its clauses are now the theorems `hbaseLevelCorrectedDerived` and
  `hequivCorrectedDerived` of
  `RequestProject/Vasiu/StandardModularVa3CorrectedHeckeEquivariance.lean`;
* `honestM1WitnessCorrectedDerived` — the honest modular M1 witness, whose only
  argument is nonconstancy of the base tower.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3FullHecke
open StandardModularDeckCharacter
open StandardModularCorrectedCompactQuotient
open Va3EffectiveGaloisComponentDescent
open VasiuICM.FiniteGroupQuotient

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)
  (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
  (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
  (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
  (P : Va3FiniteAdelicMapCompatibility M.transferData
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
    M.va3ComponentComparisonC (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))

/-! ## 1. Deck invariance of the descended cover morphism -/

include htop hlc htd P in
/-- **The descended cover morphism is invariant under the order-two deck
action** ([Va3, Lemma 6.2.3] and [Va3, §3.2.7(2)]).

Every deck class is the level-three determinant character of some element of
the corrected compact open subgroup `H₀⁺`
(`correctedCompactOpen_deckCharacter_surjective`); the stabilizer action of
that element is the deck automorphism (`descendedStabilizerAction_eq_deck`);
and the stabilizer action of an element of `𝒽₀` preserves the descended
morphism to the ambient model
(`descendedToAmbient_compact_invariant`). -/
theorem descendedCoverMorphism_deck_invariant (d : Multiplicative (ZMod 2)) :
    (M.descendedDeckAction M.va3K d).toHom ≫ descendedCoverMorphism M =
      descendedCoverMorphism M := by
  obtain ⟨g, hg, hchar⟩ := correctedCompactOpen_deckCharacter_surjective p hp five_le_p d
  have hstab : M.va3Q.descendedStabilizerAction M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)
      ⟨g, Subgroup.mem_top g⟩ =
      M.descendedDeckAction M.va3K (standardModularDeckCharacter g) :=
    M.descendedStabilizerAction_eq_deck M.va3K htop hlc htd ⟨g, Subgroup.mem_top g⟩
  have hinv := M.va3Q.descendedToAmbient_compact_invariant M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP ⟨⟨g, Subgroup.mem_top g⟩, hg⟩
  rw [hstab, hchar] at hinv
  exact hinv

/-- The two deck classes, indexed by `Bool`: the identity and the generator. -/
def deckElt : Bool → Multiplicative (ZMod 2)
  | false => 1
  | true => Multiplicative.ofAdd (1 : ZMod 2)

/-! ## 2. The graph sections of the deck action cover the fibre square -/

/-- **The graph sections of the order-two deck action cover the fibre square
`𝒞_p ×_{𝓜_{O_(v₂)}} 𝒞_p`.**

This is `deckTorsorCovering` read for the deck group itself rather than for the
compact open subgroup: the generic covering statement
`twoGraphsCover_genericFibreMap_descendedToAmbient` is already about the deck
automorphism, and the passage to the integral model is the same density
argument (`graphs_cover_of_generic_graphs_cover`). -/
theorem deckGraphsCover :
    ∀ z : (pullback (descendedCoverMorphism M) (descendedCoverMorphism M) : Scheme.{0}),
      ∃ d : Multiplicative (ZMod 2),
        z ∈ Set.range (torsorGraph (descendedCoverMorphism M)
          ((M.descendedDeckAction M.va3K d).toHom)
          (descendedCoverMorphism_deck_invariant M htop hlc htd P d)).base := by
  classical
  haveI : IsIntegralHom (descendedCoverMorphism M) := integral_descendedCoverMorphism M
  haveI : IsAffineHom (descendedCoverMorphism M) := inferInstance
  intro z
  obtain ⟨i, hi⟩ :=
    graphs_cover_of_generic_graphs_cover (descendedCoverMorphism M)
      (descendedCoverMorphism_over M) (iota := Bool)
      (fun b => (M.descendedDeckAction M.va3K (deckElt b)).toHom)
      (fun b => by
        show IsIso (M.descendedDeckAction M.va3K (deckElt b)).toHom
        rw [← FiniteLevel.AutOver.toIso_hom (M.descendedDeckAction M.va3K (deckElt b))]
        infer_instance)
      (fun b => descendedCoverMorphism_deck_invariant M htop hlc htd P (deckElt b))
      (fun b => FiniteLevel.AutOver.toHom_over (M.descendedDeckAction M.va3K (deckElt b)))
      (M.va3Q.descendedComponent_smooth
        (M.va3SourceIntegralComponentI.galoisComponentDescentDatum
          M.va3SourceExtensionDataA M.va3K))
      (etale_descendedCoverMorphism M) inferInstance
      (fun w => by
        obtain ⟨phi, hphi, hinvphi, hw⟩ :=
          (twoGraphsCover_genericFibreMap_descendedToAmbient M
            M.va3K).exists_mem_range_torsorGraph w
        have hone : (M.descendedDeckAction M.va3K (deckElt false)).toHom = 𝟙 _ := by
          show (M.descendedDeckAction M.va3K 1).toHom = 𝟙 _
          rw [map_one, FiniteLevel.AutOver.toHom_one]
        rcases hphi with rfl | rfl
        · exact ⟨false, mem_range_torsorGraph_congr
            ((ICMGeometry.genericFibreMap_congr _ (Category.id_comp _) hone).trans
              (ICMGeometry.genericFibreMap_id _)) hw⟩
        · exact ⟨true, hw⟩) z
  exact ⟨deckElt i, hi⟩

/-! ## 3. The quotient -/

include htop hlc htd P in
/-- **The descended cover morphism is a global fpqc `ℤ/2`-torsor for the deck
action.** -/
theorem isGlobalFpqcTorsor_descendedCoverMorphism_deck :
    IsGlobalFpqcTorsor (M.descendedDeckAction M.va3K) ⊤ (descendedCoverMorphism M) := by
  haveI : IsIntegralHom (descendedCoverMorphism M) := integral_descendedCoverMorphism M
  haveI : Etale (descendedCoverMorphism M) := etale_descendedCoverMorphism M
  refine isGlobalFpqcTorsor_of_graphs_cover _ _ _
    (fun d _ => descendedCoverMorphism_deck_invariant M htop hlc htd P d) inferInstance
    inferInstance (surjective_descendedCoverMorphism M) (fun d _ => ?_) (fun z => ?_)
  · haveI : IsIso (M.descendedDeckAction M.va3K d).toHom := by
      rw [← FiniteLevel.AutOver.toIso_hom (M.descendedDeckAction M.va3K d)]
      infer_instance
    exact isOpenImmersion_torsorGraph _ _ _
  · obtain ⟨d, hd⟩ := deckGraphsCover M htop hlc htd P z
    exact ⟨d, Subgroup.mem_top d, hd⟩

include htop hlc htd P in
/-- **Va3 6.2.3's order-two quotient `𝒞_p ⟶ 𝒞_p/𝒽₀`, as a theorem**: the actual
adjoint base model is the quotient of the Mumford-descended component by the
deck group, with the universal property against all scheme targets. -/
theorem isFiniteLevelQuotient_descendedCoverMorphism_deck :
    FiniteLevel.IsFiniteLevelQuotient (M.descendedDeckAction M.va3K) ⊤
      (descendedCoverMorphism M) :=
  isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (isGlobalFpqcTorsor_descendedCoverMorphism_deck M htop hlc htd P)

include htop hlc htd P in
/-- The order-two quotient datum of [Va3, Lemma 6.2.3], constructed: the
quotient scheme is the actual adjoint base model `𝓜_{O_(v₂)}` and the
projection is the actual Hodge-cover morphism of [Va3, 6.1.2]. -/
def deckQuotientDerived : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction M.va3K) ⊤ where
  Q := M.transferData.baseModelOverTargetPrime.carrier
  proj := descendedCoverMorphism M
  isQuotient := isFiniteLevelQuotient_descendedCoverMorphism_deck M htop hlc htd P

/-- Its structure morphism over the target reflex ring is the structure
morphism of the actual adjoint base model. -/
theorem deckQuotientDerived_structMor :
    (deckQuotientDerived M htop hlc htd P).structMor =
      M.transferData.baseModelOverTargetPrime.structureMorphism := by
  refine (deckQuotientDerived M htop hlc htd P).isQuotient.hom_ext ?_
  rw [FiniteLevel.FiniteLevelQuotient.proj_structMor]
  exact (descendedCoverMorphism_over M).symm

/-- **Va3 6.2.3's smoothness clause for `𝒞_p/𝒽₀`**: the quotient is the ambient
model, which is smooth over the target reflex ring. -/
theorem deckQuotientDerived_smooth :
    Smooth (deckQuotientDerived M htop hlc htd P).structMor := by
  rw [deckQuotientDerived_structMor M htop hlc htd P]
  exact M.transferData.baseModelOverTargetPrime_smooth

/-- **Va3 6.2.3's local finite-type clause for `𝒞_p/𝒽₀`**, a consequence of
smoothness. -/
theorem deckQuotientDerived_locallyOfFiniteType :
    LocallyOfFiniteType (deckQuotientDerived M htop hlc htd P).structMor := by
  haveI := deckQuotientDerived_smooth M htop hlc htd P
  infer_instance

/-- **Va3 6.2.3's quasi-compactness clause for `𝒞_p/𝒽₀`**: the projection `ν` is
surjective and `𝒞_p` is quasi-compact over the target reflex ring, so the
quotient is too. -/
theorem deckQuotientDerived_quasiCompact :
    QuasiCompact (deckQuotientDerived M htop hlc htd P).structMor := by
  haveI : Surjective (descendedCoverMorphism M) := surjective_descendedCoverMorphism M
  refine quasiCompact_of_surjective_comp (descendedCoverMorphism M) _
    ((surjective_descendedCoverMorphism M).surj) ?_
  rw [deckQuotientDerived_structMor M htop hlc htd P, descendedCoverMorphism_over M]
  exact M.hqc

/-! ## 4. The corrected Hecke inputs, with no caller bundle left -/

/-- [Va3, §2.1] for the actual ambient group `G₂(𝔸_f)`: it is a topological
group.  This is not an input — it is the theorem
`StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup`. -/
theorem htopFullDerived :
    @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _ :=
  StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup

/-- [Va3, §2.1] for the actual ambient group `G₂(𝔸_f)`: it is totally
disconnected.  This is not an input — it is the theorem
`StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected`. -/
theorem htdFullDerived :
    @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology :=
  StandardModularAdelicTopologicalGroup.fullAmbientGroup_totallyDisconnected

/-- [Va3, §2.1] for the actual ambient group `G₂(𝔸_f)`: it is locally compact.
This is not an input — it is the theorem
`StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact`, whose
proof is that the integral level of `G₂(𝔸_f)` is a compact open subgroup. -/
theorem hlcFullDerived :
    @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology :=
  StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact

/-- **Va3 6.2.3's field `P` at the corrected compact open subgroup, at the
actual ambient topological group**: the argument-free
`va3PCorrectedDerived` of `StandardModularVa3CorrectedHeckeEquivariance`.

Its base generic action is not a caller input: the full ambient action of
`G₂(𝔸_f)` is coequalized by the generic Shimura morphism into the ambient
adjoint object ([Va3, §3.2.7(2)]), so the honest action at this index is the
trivial one, and both [Va3, §3.2.3(1)] level-triviality and [Va3, §2.4]
equivariance are theorems. -/
def va3PDerived (M : ActualModularProductionInput p hp five_le_p) :
    Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHCorrected htopFullDerived hlcFullDerived
        htdFullDerived) :=
  M.va3PCorrectedDerived htopFullDerived hlcFullDerived htdFullDerived

/-- **Every clause of `Va3CorrectedHeckeInputs` is a theorem.**

The five clauses of Va3 6.2.3 about `𝒞_p/𝒽₀` — the order-two quotient datum,
its pro-étale realization ([Va3, 6.1.2]: `ν` is étale and surjective), its
smoothness, its local finite type and its quasi-compactness — are all
constructed above, from the deck torsor property of the descended cover
morphism.  The reduced caller bundle `Va3CorrectedHeckeCore`, which used to
carry [Va3, §3.2.3(1)] level-triviality and [Va3, §2.4] equivariance, is gone:
both are now theorems (`hbaseLevelCorrectedDerived`, `hequivCorrectedDerived`),
so this bundle has no caller input at all. -/
def correctedHeckeInputsDerived : Va3CorrectedHeckeInputs M where
  deckQuotient :=
    deckQuotientDerived M htopFullDerived hlcFullDerived htdFullDerived (va3PDerived M)
  deckRealization := Classical.choice (descendedToAmbient_isVasiuProEtaleCover M M.va3K)
  deckSmooth :=
    deckQuotientDerived_smooth M htopFullDerived hlcFullDerived htdFullDerived (va3PDerived M)
  deckFiniteType :=
    deckQuotientDerived_locallyOfFiniteType M htopFullDerived hlcFullDerived htdFullDerived
      (va3PDerived M)
  deckQuasiCompact :=
    deckQuotientDerived_quasiCompact M htopFullDerived hlcFullDerived htdFullDerived
      (va3PDerived M)

/-- **Va3 Lemma 6.2.3's source package at the corrected compact open subgroup,
with no Hecke caller bundle**: all seventeen fields are internal, and the only
whole package has no caller input left. -/
def va3SourceDataDerived : Va3Lemma623SourceData M.transferData :=
  va3SourceDataProducerCorrectedFinal M (correctedHeckeInputsDerived M)

/-- **The transfer produced from the internal corrected package is
nontrivial.** -/
theorem hasNontrivialTransfer_va3SourceDataDerived :
    (va3SourceDataDerived M).HasNontrivialTransfer :=
  hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal M (correctedHeckeInputsDerived M)

/-- **The honest modular M1 witness with no Hecke caller bundle**: its only
argument is nonconstancy of the base compact-open tower. -/
def honestM1WitnessCorrectedDerived
    (tower_nonconstant : M.transferData.baseTower.IsNonconstant) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected M.transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  honestM1WitnessCorrectedFinal M (correctedHeckeInputsDerived M) tower_nonconstant

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.isFiniteLevelQuotient_descendedCoverMorphism_deck
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.deckQuotientDerived_quasiCompact
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.correctedHeckeInputsDerived
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.hasNontrivialTransfer_va3SourceDataDerived
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrectedDerived

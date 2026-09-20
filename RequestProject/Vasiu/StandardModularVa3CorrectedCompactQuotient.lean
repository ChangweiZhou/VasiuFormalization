import RequestProject.Vasiu.StandardModularVa3CorrectedHeckeStabilizer
import RequestProject.Vasiu.StandardModularCorrectedCompactQuotient

/-!
# Va3 6.2.3's field `R` at the corrected compact open subgroup `H₀⁺`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the quotient `𝒞_p → 𝒞_p/𝒽₀` of the
  selected integral component by the compact open subgroup `𝒽₀ ⊆ 𝒽`, its
  Deligne-continuity (pro-étale cover), and its smoothness and finite type over
  the target reflex ring.
* `Va3_src/Va3_2003.tex`, §3.2.3(1): the extension property, which propagates a
  generic Hecke automorphism uniquely to the integral model.
* `Va3_src/Va3_2003.tex`, §3.4.5: "`𝓜/H₀` is the quotient of `𝓜/H̃₀` by the
  finite group `H₀/H̃₀`" — the two-stage factorization used below.

## What is constructed here

At the corrected level `𝒽₀ = H₀⁺ = ⟨K(3), δ⟩` the compact open subgroup no
longer acts trivially, so the projection of the previous round,
`FiniteLevel.quotientOfTrivialAction`, is **not** available and is not used.
Instead the field `R` is built through the source's own two-stage
factorization of §3.4.5:

`𝒞_p ⟶ 𝒞_p/K(3) ⟶ (𝒞_p/K(3))/(H₀⁺/K(3))`.

* `descendedStabilizerAction_levelThree_eq_one` — the first stage: the
  principal level-three subgroup acts trivially on `𝒞_p`, because the
  constructed level-three determinant character is trivial on `K(3)`; so
  `𝒞_p/K(3) = 𝒞_p` (`correctedStageOneQuotient`).
* `descendedDeckAction` — the actual action of the order-two group
  `H₀⁺/K(3) ≃ ℤ/2` on `𝒞_p`: the deck part of the ambient full Hecke action,
  transported to the descended component and extended to the integral model by
  the extension property.  `descendedStabilizerAction_eq_deck` proves that the
  whole ambient stabilizer action *is* this order-two action read through the
  determinant character, which is the factorization hypothesis of §3.4.5.
* `va3TargetComponentCompactQuotientDataRCorrected` — the field `R`, whose
  projection is the second-stage order-two quotient transported along
  `FiniteLevelQuotient.ofFactorization`; the universal property against **all**
  scheme targets is the one of that order-two quotient
  (`va3RCorrected_isQuotient`).
* `va3RCorrected_two_stage` — the exact relation between the compact-open
  quotient and the explicit two-stage quotient.
* `va3RCorrected_proj_not_isIso`, `deckStageQuotient_proj_not_isIso` — the
  corrected projection, and the finite deck quotient itself, are **not**
  invertible, in contrast with the rejected principal level three, whose
  projection was the identity.

The order-two quotient datum `Dq` of `𝒞_p`, together with its pro-étale
realization and the smoothness/finite-type clauses, is the source's own
assertion in Lemma 6.2.3 about `𝒞_p/𝒽₀`; it is an explicit argument here
because `𝒞_p` is the caller-supplied Mumford-descended component.  The
concrete counterpart of `Dq` for the integral level-three model is constructed
in `StandardModularCorrectedCompactQuotient`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u v w

variable {O : Type u} [CommRing O]
  (T : HealthyRegularTestClass O) {M : Scheme.{u}}
  (f : M ⟶ baseScheme O) (hsm : Smooth f)
  (hep : HasExtensionProperty T f)

/-- **The extension of a generic Hecke action depends only on the generic
automorphism.**

Informal source: Va3, §3.2.3(1) — the extension property extends a generic
automorphism uniquely.  If two elements of two (possibly different) groups act
by the same automorphism of the generic fibre, then their unique extensions to
the integral model coincide.  This is what makes a level action which factors
through a finite quotient group extend to an action of that finite group. -/
theorem extendGenericAction_congr
    {Gamma : Type v} [Group Gamma] {Delta : Type w} [Group Delta]
    (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))
    (tau : FiniteLevel.HeckeAction Delta (genericFibreStruct f))
    (gamma : Gamma) (delta : Delta) (h : rho gamma = tau delta) :
    extendGenericAction T f hsm hep rho gamma =
      extendGenericAction T f hsm hep tau delta := by
  apply FiniteLevel.AutOver.toHom_injective
  refine hep.hom_ext (T.healthy_of_smooth f hsm)
    (FiniteLevel.AutOver.toHom_over (extendGenericAction T f hsm hep rho gamma))
    (FiniteLevel.AutOver.toHom_over (extendGenericAction T f hsm hep tau delta)) ?_
  rw [extendGenericAction_generic, extendGenericAction_generic, h]

end ICMGeometry

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke
open StandardModularDeckTargetAction
open StandardModularDeckCharacter StandardModularDeckLift
open StandardModularCorrectedCompactOpen
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 1. The order-two deck action of the ambient group, as a group action -/

section Ambient

variable (five_le_p : 5 ≤ p)

/-- The deck (determinant) part of the ambient full Hecke action, as an action
of the order-two group `H₀⁺/K(3) ≃ ℤ/2` itself, transported to the generic
Shimura variety attached by the actual modular boundary. -/
def deckAmbientActionAt
    (G : AffineGroupHopf.{0, 0} ℚ) (Hl : FiniteAdelicLevel G)
    (w : ReflexPrimeDatum (boundary.reflexField (.adjoint)))
    (hw : w = basePrime p hp) :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
        G Hl (.target) (boundary.reflexField (.adjoint)) w).structureMorphism := by
  subst hw
  exact MonoidHom.comp
    (MulEquiv.toMonoidHom (gsvAutCongr
      (actualModularBoundary_target (exactModularGenericPackage p hp five_le_p) G Hl)).symm)
    (deckTargetAction p hp five_le_p)

omit [Fact p.Prime] in
theorem deckAmbientActionAt_apply
    (G : AffineGroupHopf.{0, 0} ℚ) (Hl : FiniteAdelicLevel G)
    (d : Multiplicative (ZMod 2)) :
    deckAmbientActionAt five_le_p G Hl (basePrime p hp) rfl d =
      (gsvAutCongr
        (actualModularBoundary_target
          (exactModularGenericPackage p hp five_le_p) G Hl)).symm
        (deckTargetAction p hp five_le_p d) := rfl

omit [Fact p.Prime] in
/-- **The ambient full Hecke action factors through the order-two deck group**
along the level-three determinant character: this is the factorization
hypothesis of [Va3, §3.4.5] at the ambient level. -/
theorem fullAmbientActionAt_eq_deckComp
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (G : AffineGroupHopf.{0, 0} ℚ) (Hl : FiniteAdelicLevel G)
    (w : ReflexPrimeDatum (boundary.reflexField (.adjoint)))
    (hw : w = basePrime p hp) :
    fullAmbientActionAt five_le_p chi G Hl w hw =
      (deckAmbientActionAt five_le_p G Hl w hw).comp chi := by
  subst hw
  refine MonoidHom.ext fun g => ?_
  rw [fullAmbientActionAt_apply, fullTargetAction_eq_deck]
  rfl

end Ambient

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-! ## 2. The order-two action on the selected component and on `C_p` -/

/-- The actual order-two deck action of `H₀⁺/K(3)` on the target generic
Shimura variety of the production datum. -/
def targetDeckAmbientAction :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      M.transferData.targetGenericShimuraVariety.structureMorphism :=
  deckAmbientActionAt five_le_p _ _ M.transferData.targetPrime
    (StandardModularVa3Arithmetic.targetPrime_eq M.transferData)

omit [Fact p.Prime] in
/-- **The full ambient action is the deck action read through the constructed
level-three determinant character** ([Va3, §3.4.5]). -/
theorem targetFullAmbientAction_eq_deckComp
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2)) :
    M.targetFullAmbientAction chi = M.targetDeckAmbientAction.comp chi :=
  fullAmbientActionAt_eq_deckComp five_le_p chi _ _ _ _

/-- The order-two deck action on the selected connected component. -/
def componentDeckGenericAction :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      (M.va3ComponentComparisonC.targetComponentOverBase.inclusion ≫
        M.transferData.targetGenericShimuraVariety.structureMorphism) :=
  (autOverCongr
      (Category.id_comp
        M.transferData.targetGenericShimuraVariety.structureMorphism).symm).toMonoidHom.comp
    M.targetDeckAmbientAction

/-- The component action carried by the corrected field `H` factors through the
order-two deck group. -/
theorem va3HCorrected_genericAction_eq
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).genericAction gamma =
      M.componentDeckGenericAction (standardModularDeckCharacter gamma.1) := by
  have h : M.targetFullAmbientAction standardModularDeckCharacter gamma.1 =
      M.targetDeckAmbientAction (standardModularDeckCharacter gamma.1) := by
    rw [M.targetFullAmbientAction_eq_deckComp]
    rfl
  exact congrArg (fun a =>
    (autOverCongr
      (Category.id_comp
        M.transferData.targetGenericShimuraVariety.structureMorphism).symm) a) h

/-- The order-two deck action transported to the generic fibre of the
Mumford-descended component `C_p`. -/
def descendedDeckGenericAction
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      (ICMGeometry.genericFibreStruct
        (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism) :=
  Va3GenericComponentComparison.transportAction
    ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K).symm
    ((M.va3EffectiveGaloisComponentDescentQ K).descendedTargetGenericComparison_inv_over
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K)
    M.componentDeckGenericAction

/-- The transported stabilizer action on the generic fibre of `C_p` factors
through the order-two deck group. -/
theorem descendedGenericStabilizerAction_eq_deck
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedGenericStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) gamma =
      M.descendedDeckGenericAction K (standardModularDeckCharacter gamma.1) := by
  apply FiniteLevel.AutOver.toHom_injective
  rw [Va3EffectiveGaloisComponentDescent.descendedGenericStabilizerAction_toHom,
    M.va3HCorrected_genericAction_eq htop hlc htd gamma,
    descendedDeckGenericAction, Va3GenericComponentComparison.transportAction_toHom]
  rfl

/-- **The actual order-two action of `H₀⁺/K(3)` on the Mumford-descended
integral component `C_p`**, obtained from the generic deck action by the
extension property of [Va3, §3.2.3(1)]. -/
def descendedDeckAction
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    FiniteLevel.HeckeAction (Multiplicative (ZMod 2))
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism :=
  ICMGeometry.extendGenericAction
    M.transferData.targetGenericShimuraVariety.testClass
    (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism
    ((M.va3EffectiveGaloisComponentDescentQ K).descendedComponent_smooth
      (M.va3SourceIntegralComponentI.galoisComponentDescentDatum
        M.va3SourceExtensionDataA K))
    (M.va3SourceIntegralComponentI.descendedComponent_extensionProperty
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K))
    (M.descendedDeckGenericAction K)

/-- **The stabilizer action on `C_p` is the order-two deck action read through
the determinant character** — the factorization hypothesis of [Va3, §3.4.5] on
the integral model. -/
theorem descendedStabilizerAction_eq_deck
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) gamma =
      M.descendedDeckAction K (standardModularDeckCharacter gamma.1) :=
  ICMGeometry.extendGenericAction_congr _ _ _ _ _ _ _ _
    (M.descendedGenericStabilizerAction_eq_deck K htop hlc htd gamma)

/-- **The deck lift acts nontrivially through the order-two action on `C_p`.**
So the second stage of the two-stage quotient is a genuine order-two quotient
and not an identity. -/
theorem descendedDeckAction_generator_ne_one
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    M.descendedDeckAction K (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro hone
  refine M.va3HCorrected_descendedStabilizerAction_ne_one K htop hlc htd ?_
  rw [M.descendedStabilizerAction_eq_deck K htop hlc htd
      ⟨deckLift, Subgroup.mem_top deckLift⟩,
    StandardModularDeckLiftAction.standardModularDeckCharacter_deckLift_eq_generator,
    hone]

/-! ## 3. The first stage: `C_p/K(3) = C_p` -/

/-- **The principal level-three subgroup acts trivially on `C_p`.**  This is the
first stage of the two-stage factorization of [Va3, §3.4.5]: the constructed
level-three determinant character is trivial on `K(3)`, because the determinant
of a matrix congruent to `1` modulo three is congruent to `1`. -/
theorem descendedStabilizerAction_levelThree_eq_one
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (gamma : (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer)
    (hgamma : gamma.1 ∈ levelThreeCompactOpen p hp five_le_p) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) gamma = 1 := by
  rw [M.descendedStabilizerAction_eq_deck K htop hlc htd gamma,
    standardModularDeckCharacter_eq_one_of_levelThree p hp five_le_p _ hgamma, map_one]

/-- **The first stage `C_p ⟶ C_p/K(3)` of the two-stage quotient.**  Since
`K(3)` acts trivially it is the identity, with its universal property. -/
def correctedStageOneQuotient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    FiniteLevel.FiniteLevelQuotient
      ((M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
      ((levelThreeCompactOpen p hp five_le_p).comap
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer.subtype) :=
  FiniteLevel.quotientOfTrivialAction _ _ fun gamma hgamma => by
    rw [M.descendedStabilizerAction_levelThree_eq_one K htop hlc htd gamma hgamma]
    rfl

theorem correctedStageOneQuotient_proj
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.correctedStageOneQuotient K htop hlc htd).proj =
      𝟙 (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.carrier := rfl

/-! ## 4. The corrected field `R` -/

/-- The level-three determinant character on the component stabilizer: the
surjection `H₀⁺ ↠ H₀⁺/K(3)` of [Va3, §3.4.5]. -/
def deckCharacterOnStabilizer
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology) :
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer →*
      Multiplicative (ZMod 2) :=
  standardModularDeckCharacter.comp
    (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).stabilizer.subtype

/-- **`H₀⁺` realizes the whole order-two deck group.**  The witness of the
nontrivial class is the adelic deck lift `δ`; this is the surjectivity clause
of [Va3, §3.4.5]. -/
theorem deckCharacterOnStabilizer_surjective_on_compactOpen
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (d : Multiplicative (ZMod 2)) :
    ∃ gamma ∈ (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).compactOpen.toSubgroup,
      M.deckCharacterOnStabilizer htop hlc htd gamma = d := by
  obtain ⟨g, hg, hgd⟩ :=
    StandardModularCorrectedCompactQuotient.correctedCompactOpen_deckCharacter_surjective
      p hp five_le_p d
  exact ⟨⟨g, Subgroup.mem_top g⟩, hg, hgd⟩

/-- **Va3 Lemma 6.2.3's field `R` at the corrected compact open subgroup.**

Informal source: Va3, Lemma 6.2.3 (`𝒞_p → 𝒞_p/𝒽₀`, its Deligne-continuity,
smoothness and finite type) together with §3.4.5 (the two-stage factorization).

The projection is **not** produced by `FiniteLevel.quotientOfTrivialAction`: it
is the projection of the actual order-two quotient `Dq` of `𝒞_p` by the deck
group `H₀⁺/K(3)`, transported to a quotient by the whole of `H₀⁺` through the
factorization principle `FiniteLevelQuotient.ofFactorization`
([Va3, §3.4.5]).  The full universal property against all scheme targets is
inherited from `Dq`.

The arguments are exactly Va3 6.2.3's own assertions about `𝒞_p/𝒽₀`: the
order-two quotient `Dq`, its pro-étale realization, and its smoothness,
local finite type and quasi-compactness over the target reflex ring. -/
def va3TargetComponentCompactQuotientDataRCorrected
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (Dq : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction K) ⊤)
    (realization : ProEtale.VasiuProEtaleCoverData Dq.proj)
    (hsm : Smooth Dq.structMor)
    (hft : LocallyOfFiniteType Dq.structMor)
    (hqc : QuasiCompact Dq.structMor) :
    Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd) where
  quotient :=
    FiniteLevel.FiniteLevelQuotient.ofFactorization
      (M.deckCharacterOnStabilizer htop hlc htd)
      (fun gamma _ => M.descendedStabilizerAction_eq_deck K htop hlc htd gamma)
      (M.deckCharacterOnStabilizer_surjective_on_compactOpen htop hlc htd) Dq
  realization := realization
  quotient_smooth := by
    rw [FiniteLevel.FiniteLevelQuotient.ofFactorization_structMor]
    exact hsm
  quotient_locallyOfFiniteType := by
    rw [FiniteLevel.FiniteLevelQuotient.ofFactorization_structMor]
    exact hft
  quotient_quasiCompact := by
    rw [FiniteLevel.FiniteLevelQuotient.ofFactorization_structMor]
    exact hqc

/-- The corrected field `R` projects by the order-two deck quotient itself. -/
theorem va3RCorrected_proj
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (Dq : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction K) ⊤)
    (realization : ProEtale.VasiuProEtaleCoverData Dq.proj)
    (hsm : Smooth Dq.structMor)
    (hft : LocallyOfFiniteType Dq.structMor)
    (hqc : QuasiCompact Dq.structMor) :
    (M.va3TargetComponentCompactQuotientDataRCorrected K htop hlc htd Dq realization
        hsm hft hqc).quotient.proj = Dq.proj := rfl

/-- **The universal property of the corrected compact-open quotient**: the
projection exhibits its target as `𝒞_p/H₀⁺` against every scheme target. -/
theorem va3RCorrected_isQuotient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (Dq : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction K) ⊤)
    (realization : ProEtale.VasiuProEtaleCoverData Dq.proj)
    (hsm : Smooth Dq.structMor)
    (hft : LocallyOfFiniteType Dq.structMor)
    (hqc : QuasiCompact Dq.structMor) :
    FiniteLevel.IsFiniteLevelQuotient
      ((M.va3EffectiveGaloisComponentDescentQ K).descendedStabilizerAction
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
        (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd))
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd).compactOpen.toSubgroup
      Dq.proj :=
  (M.va3TargetComponentCompactQuotientDataRCorrected K htop hlc htd Dq realization
    hsm hft hqc).quotient.isQuotient

/-- **The exact relation between the compact-open quotient and the two-stage
quotient of [Va3, §3.4.5]**: the projection `𝒞_p ⟶ 𝒞_p/H₀⁺` is the first-stage
projection `𝒞_p ⟶ 𝒞_p/K(3)` followed by the order-two deck quotient
`𝒞_p/K(3) ⟶ (𝒞_p/K(3))/(H₀⁺/K(3))`. -/
theorem va3RCorrected_two_stage
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (Dq : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction K) ⊤)
    (realization : ProEtale.VasiuProEtaleCoverData Dq.proj)
    (hsm : Smooth Dq.structMor)
    (hft : LocallyOfFiniteType Dq.structMor)
    (hqc : QuasiCompact Dq.structMor) :
    (M.va3TargetComponentCompactQuotientDataRCorrected K htop hlc htd Dq realization
        hsm hft hqc).quotient.proj =
      (M.correctedStageOneQuotient K htop hlc htd).proj ≫ Dq.proj :=
  (Category.id_comp Dq.proj).symm

/-- **Pro-étale / finite-level compatibility of the corrected quotient**: the
corrected projection is a Vasiu pro-étale cover, i.e. the Deligne-continuity
clause of Va3 6.2.3 holds at the corrected level. -/
theorem va3RCorrected_projection_proEtale
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (Dq : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction K) ⊤)
    (realization : ProEtale.VasiuProEtaleCoverData Dq.proj)
    (hsm : Smooth Dq.structMor)
    (hft : LocallyOfFiniteType Dq.structMor)
    (hqc : QuasiCompact Dq.structMor) :
    ProEtale.IsVasiuProEtaleCover Dq.proj :=
  (M.va3TargetComponentCompactQuotientDataRCorrected K htop hlc htd Dq realization
    hsm hft hqc).projection_proEtale

/-- **The finite deck quotient is not invertible.**  The order-two action of
`H₀⁺/K(3)` on `𝒞_p` is nontrivial, so its quotient projection is not an
isomorphism: the second stage genuinely removes the deck class. -/
theorem deckStageQuotient_proj_not_isIso
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (Dq : FiniteLevel.FiniteLevelQuotient (M.descendedDeckAction K) ⊤) :
    ¬ IsIso Dq.proj :=
  FiniteLevelQuotientNontriviality.finiteLevelQuotient_proj_not_isIso_of_action_ne_one
    Dq (Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2)))
    (M.descendedDeckAction_generator_ne_one K htop hlc htd)

/-- **The corrected compact-quotient projection is not an isomorphism.**

This is the exact opposite of the rejected principal level three, whose
projection was the identity (`va3RFull_proj_isIso_of_chi_trivial`), and it is
the reason the degree-two obstruction of
`isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` no longer
applies. -/
theorem va3RCorrected_proj_not_isIso
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility)
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA K (M.va3EffectiveGaloisComponentDescentQ K)
      (M.va3TargetComponentStabilizerDataHCorrected htop hlc htd)) :
    ¬ IsIso R.quotient.proj :=
  FiniteLevelQuotientNontriviality.finiteLevelQuotient_proj_not_isIso_of_action_ne_one
    R.quotient (M.deckLift_mem_va3HCorrected_compactOpen htop hlc htd)
    (M.va3HCorrected_descendedStabilizerAction_ne_one K htop hlc htd)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.extendGenericAction_congr
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.descendedStabilizerAction_eq_deck
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3TargetComponentCompactQuotientDataRCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3RCorrected_two_stage
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3RCorrected_proj_not_isIso

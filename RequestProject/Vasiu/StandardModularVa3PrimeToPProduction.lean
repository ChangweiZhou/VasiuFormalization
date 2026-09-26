import RequestProject.Vasiu.StandardModularVa3DeckQuotientDerived
import RequestProject.Vasiu.StandardModularHeckePrimeToPModel

/-!
# The actual modular production over the source-faithful prime-to-`p` carrier

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3 1), 2): the integral canonical model is the
  **full** prime-to-`p` object `𝓜`, with its `G^{ad}(𝔸_f^p)`-action and its
  finite-level quotients `𝓜/H^p`; below the base level `H₀` these quotients are
  smooth of finite type over `O_(v)` and the transitions are finite étale.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model `𝓜₁ ⟶ 𝓜`.

## What this module does

`ActualModularProductionInput` (the production datum at the exact generic
boundary of `StandardModularActualGenericBoundary` /
`StandardModularActualExactPresentation`) carried two fields which the
source-faithful prime-to-`p` carrier
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` already contains in
stronger form: the base integral model and its compact-open tower.  This module
builds them from that carrier and derives from it the two remaining wiring
inputs of the corrected honest M1 witness:

* `productionBaseModel` — the base integral model of the production is the
  actual compact-open quotient `𝓜/H^p_fine` of the strong carrier, at the exact
  compact open subgroup `H^p_fine` of the corrected production level; it is a
  finite-level object, as [Va3, 3.2.3 2)] requires, not the projective limit;
* `productionBaseModel_quasiCompact` — hence **Va3 6.2.3's quasi-compactness
  clause is a theorem**: `𝓜/H^p_fine` is of finite type over `O_(v)`
  (`IsSmoothLevelTower.quasiCompact`).  This is exactly the former wiring input
  the former wiring input `hqcBase`, now the production datum's own field
  `baseModel_quasiCompact`;
* `coarserLevelTower` — the compact-open tower of the production is the actual
  tower of coarser levels `𝓜/H^p_fine ⟶ 𝓜/H^p` (`H^p_fine ⊆ H^p ⊆ H₀`) of
  [Va3, 3.2.3 2)], not a caller-chosen tower;
* `coarserLevelTower_isNonconstant` — hence **nonconstancy of the tower is a
  theorem**, by the anti-vacuity witness of the strong carrier: the transition
  `𝓜/H^p_fine ⟶ 𝓜/H^p(3)` is not an isomorphism
  (`ModularPrimeToPICM.transition_fineLevel_not_isIso`).  No second nonconstancy
  theorem is proved: this is the one already carried by the strong Hecke
  carrier;
* `ofPrimeToP` — the production datum over the strong carrier: its only
  remaining arguments are the genuine source clauses of [Va3, 3.2.3] and
  [Va3, 6.1.2] about the Hodge cover, and the integral-canonical-model clause
  for the finite level;
* `honestM1WitnessCorrected` — the honest modular M1 witness at the corrected
  compact open subgroup over that datum, with **no** wiring input, **no**
  corrected-Hecke bundle and **no** tower-nonconstancy input.

## The level at which the retained clause is taken

The retained argument `baseModel_isICM` is the integral-canonical-model clause
of [Va3, 3.2.3] for the **finite level** `𝓜/H^p_fine`, not for the pro-étale
limit `𝓜`.  `StandardModularVa3PrimeToPLevelAudit` records the exact price of
that choice: the clause is *refutable* as soon as the production level is the
level-three level, because the strong carrier identifies `𝓜/H^p(3)` with the
fixed integral fine level-three model, which
`StandardModularLevelThreeNoExtensionProperty` shows has no extension property.
So `baseModel_isICM` is a statement about a strictly finer prime-to-`p` level,
and it is deliberately *not* derived from the strong carrier, whose own
extension clause `ModularPrimeToPICM.levelwiseExtension` is restricted to
`K`-morphisms coming from the full object `𝓜`.

The generic objects are untouched: the boundary is still
`actualModularBoundary (exactModularGenericPackage p hp five_le_p)`, i.e. the
exact objects of `StandardModularActualGenericBoundary` and
`StandardModularActualExactPresentation`.  The index-blind boundary
`ModularPrimeToPICM.heckeBoundary` (recorded as a regression by
`StandardModularGenericReconstructionRegressions.heckeBoundary_is_index_blind`)
is **not** used here: the strong carrier supplies only integral-model, action
and tower structure.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 1. The base integral model of the production, from the strong carrier -/

/-- **The base integral model of the modular production**: the actual
compact-open quotient `𝓜/H^p_fine` of the source-faithful prime-to-`p` carrier
`X`, at its finest production level.

[Va3, 3.2.3 2)] attaches finite type and smoothness to the *quotients* `𝓜/H^p`,
not to the projective limit `𝓜`; the production's base model is therefore one of
those quotients. -/
def productionBaseModel (X : ModularPrimeToPICM p hp) :
    IntegralModelScheme (basePrime p hp).localRing where
  carrier := (X.levels X.fineLevel).Q
  structureMorphism := (X.levels X.fineLevel).structMor

omit [Fact p.Prime] in
/-- The production level lies below the base level `H₀` of [Va3, 3.2.3 2)]. -/
theorem fineLevel_le_baseLevel (X : ModularPrimeToPICM p hp) :
    X.fineLevel.toSubgroup ≤ X.baseLevel.toSubgroup :=
  X.fineLevel_le.trans X.levelThree_le

omit [Fact p.Prime] in
/-- **Va3 6.2.3's quasi-compactness clause, as a theorem.**

The base integral model of the production is the compact-open quotient
`𝓜/H^p_fine`, which by [Va3, 3.2.3 2)] is of finite type — in particular
quasi-compact — over `O_(v)`.  This is exactly the former caller input
`hqcBase` of the deleted bundle `Va3WiringInputs`, whose whole content was
quasi-compactness of the ambient model, and now the production datum's own
field `baseModel_quasiCompact`. -/
theorem productionBaseModel_quasiCompact (X : ModularPrimeToPICM p hp) :
    QuasiCompact (productionBaseModel X).structureMorphism :=
  X.isSmoothTower.quasiCompact (fineLevel_le_baseLevel X)

omit [Fact p.Prime] in
/-- **Va3 6.2.3's smoothness of the base model**, from [Va3, 3.2.3 2)]. -/
theorem productionBaseModel_smooth (X : ModularPrimeToPICM p hp) :
    Smooth (productionBaseModel X).structureMorphism :=
  X.isSmoothTower.smooth (fineLevel_le_baseLevel X)

/-! ## 2. The compact-open tower of the production, from the strong carrier -/

/-- **The compact-open tower below the production's base model**
([Va3, 3.2.3 2)]).

Its levels are the actual compact open subgroups `H^p` with
`H^p_fine ⊆ H^p ⊆ H₀`, its quotients are the actual `𝓜/H^p`, its projections
are the actual transitions `𝓜/H^p_fine ⟶ 𝓜/H^p`, and its transitions are the
actual natural morphisms of the source.  Nothing here is caller-selected. -/
def coarserLevelTower (X : ModularPrimeToPICM p hp) :
    FiniteLevelTower (basePrime p hp).localRing (productionBaseModel X) where
  Level := {H : CompactOpenSubgroup (primeToPGroup p hp) //
    X.fineLevel.toSubgroup ≤ H.toSubgroup ∧ H.toSubgroup ≤ X.baseLevel.toSubgroup}
  levelPreorder :=
    { le := fun i j => (j : CompactOpenSubgroup (primeToPGroup p hp)).toSubgroup ≤
        (i : CompactOpenSubgroup (primeToPGroup p hp)).toSubgroup
      le_refl := fun _ => le_refl _
      le_trans := fun _ _ _ hij hjk => hjk.trans hij }
  levelNonempty := ⟨⟨X.fineLevel, le_refl _, fineLevel_le_baseLevel X⟩⟩
  quotient := fun i =>
    { carrier := (X.levels i.1).Q
      structureMorphism := (X.levels i.1).structMor }
  projection := fun i => X.levels.transition i.2.1
  projection_over := fun i => X.levels.transition_structMor i.2.1
  transition := fun {_ _} hij => X.levels.transition hij
  transition_etale := fun {i _} hij => X.isSmoothTower.etale hij i.2.2
  transition_over := fun {_ _} hij => X.levels.transition_structMor hij
  projection_transition := fun {i j} hij => X.levels.transition_comp j.2.1 hij

omit [Fact p.Prime] in
/-- **The compact-open tower of the production is nonconstant.**

This is the nonconstancy already proved for the strong Hecke carrier
(`ModularPrimeToPICM.transition_fineLevel_not_isIso`, from the anti-vacuity
witness of the actual prime-to-`p` action): the transition
`𝓜/H^p_fine ⟶ 𝓜/H^p(3)` between two actual compact open levels is not an
isomorphism.  No new nonconstancy argument is made. -/
theorem coarserLevelTower_isNonconstant (X : ModularPrimeToPICM p hp) :
    (coarserLevelTower X).IsNonconstant :=
  ⟨⟨X.levelThree, X.fineLevel_le, X.levelThree_le⟩,
    ⟨X.fineLevel, le_refl _, fineLevel_le_baseLevel X⟩,
    X.fineLevel_le, X.transition_fineLevel_not_isIso⟩

/-! ## 3. The production datum over the strong carrier -/

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p}

/-- **The modular production datum over the source-faithful prime-to-`p`
carrier.**

The base integral model and the compact-open tower are no longer caller data:
they are the compact-open quotient `𝓜/H^p_fine` of `X` and the tower of coarser
levels of [Va3, 3.2.3 2)].  What remains are the genuine source clauses which
the strong carrier does not contain: the integral-canonical-model property of
the finite level at the *exact* adjoint generic object ([Va3, 3.2.3]) and
[Va3, 6.1.2] for the Hodge cover `𝓜₁ ⟶ 𝓜/H^p_fine`. -/
def ofPrimeToP (X : ModularPrimeToPICM p hp)
    (baseModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) (productionBaseModel X))
    (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p (productionBaseModel X) baseModel_isICM)
    (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
    (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
    (coverModel_connected : ConnectedSpace coverPresentation.model.carrier) :
    _root_.VasiuICM.StandardModularActualProduction.ActualModularProductionInput p hp five_le_p where
  baseModel := productionBaseModel X
  baseGenericIso := Classical.choose baseModel_isICM
  baseModel_isSmoothIntegralModel :=
    (Classical.choose_spec baseModel_isICM).toIsSmoothIntegralModel
  baseModel_allLevelEP := ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (Classical.choose_spec baseModel_isICM).extensionProperty⟩
  baseModel_quasiCompact := productionBaseModel_quasiCompact X
  baseTower := coarserLevelTower X
  coverPresentation := coverPresentation
  toBase_etale := toBase_etale
  toBase_surjective := toBase_surjective
  coverGenericIso := Classical.choose coverModel_isICM
  coverModel_isSmoothIntegralModel :=
    (Classical.choose_spec coverModel_isICM).toIsSmoothIntegralModel
  coverModel_connected := coverModel_connected

variable (X : ModularPrimeToPICM p hp)
variable (baseModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) (productionBaseModel X))
variable (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p (productionBaseModel X) baseModel_isICM)
variable (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
variable (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
variable (coverModel_connected : ConnectedSpace coverPresentation.model.carrier)

/-! ### The bridge: the production's base model *is* the strong carrier's
finite level

The identification is definitional, so each clause below is `rfl`; none of them
is an assumption. -/

omit [Fact p.Prime] in
/-- **Bridge, clause 1**: the integral carrier of the production's base model is
the actual compact-open quotient `𝓜/H^p_fine` of the strong prime-to-`p`
carrier. -/
theorem ofPrimeToP_baseModel_carrier :
    (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseModel.carrier =
      (X.levels X.fineLevel).Q := rfl

omit [Fact p.Prime] in
/-- **Bridge, clause 2**: the generic identification of the production is the
one of that finite level — the two generic fibres are the same scheme, and the
integral-canonical-model clause of the production identifies it with the actual
adjoint generic object of `StandardModularActualExactPresentation`. -/
theorem ofPrimeToP_genericFibre :
    ICMGeometry.genericFibre
        (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).baseModel.structureMorphism =
      ICMGeometry.genericFibre (X.levels X.fineLevel).structMor := rfl

omit [Fact p.Prime] in
/-- **Bridge, clause 3**: the structure morphisms agree. -/
theorem ofPrimeToP_baseModel_structureMorphism :
    (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseModel.structureMorphism =
      (X.levels X.fineLevel).structMor := rfl

omit [Fact p.Prime] in
/-- **Bridge, clause 4**: compatibility with the actual Hecke action of the
strong carrier.  The production's base model is the quotient of `𝓜` by the
production level, so the actual `G^{ad}(𝔸_f^p)`-action of [Va3, 3.2.3 1)]
descends to it: every element of the level fixes the projection, by the
universal property of the finite-level quotient. -/
theorem ofPrimeToP_action_invariant (h : primeToPGroup p hp)
    (hh : h ∈ X.fineLevel.toSubgroup) :
    (X.action h).toHom ≫ (X.levels X.fineLevel).proj = (X.levels X.fineLevel).proj :=
  (X.levels X.fineLevel).isQuotient.invariant h hh

omit [Fact p.Prime] in
/-- **Bridge, clause 4 (tower half)**: the projections of the production's tower
are the actual transition morphisms of the strong carrier's compact-open
system. -/
theorem ofPrimeToP_baseTower_projection
    (i : {H : CompactOpenSubgroup (primeToPGroup p hp) //
      X.fineLevel.toSubgroup ≤ H.toSubgroup ∧ H.toSubgroup ≤ X.baseLevel.toSubgroup}) :
    (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseTower.projection i =
      X.levels.transition i.2.1 := rfl

/-- **Va3 6.2.3's quasi-compactness clause over the strong carrier.**

The auxiliary caller bundle `Va3WiringInputs` no longer exists: its last field
`hqcBase` is the field `baseModel_quasiCompact` of the production datum itself,
and over the prime-to-`p` carrier that field is the theorem
`productionBaseModel_quasiCompact` — no caller supplies it any more. -/
theorem ofPrimeToP_baseModel_quasiCompact :
    QuasiCompact
      (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseModel.structureMorphism :=
  productionBaseModel_quasiCompact X

omit [Fact p.Prime] in
/-- **Nonconstancy of the production's base compact-open tower is a theorem.**

It is the nonconstancy of the strong carrier's own tower,
`coarserLevelTower_isNonconstant`, transported through the (definitional)
identification of the transfer datum's tower with the production's tower. -/
theorem baseTower_isNonconstant_ofPrimeToP :
    (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
      coverModel_isICM coverModel_connected).transferData.baseTower.IsNonconstant :=
  coarserLevelTower_isNonconstant X

/-- **The honest modular M1 witness at the corrected compact open subgroup, over
the source-faithful prime-to-`p` carrier.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (the transfer
proposition), fed by [Va3, Lemma 6.2.3] at the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`.

Compared with `honestM1WitnessCorrectedDerived`, neither quasi-compactness of
the ambient model nor the nonconstancy of the base tower is an argument: both
are theorems of the strong prime-to-`p` carrier (`productionBaseModel_quasiCompact`,
`coarserLevelTower_isNonconstant`).  Together with the previous round's
elimination of the Hecke bundle (`va3PCorrectedDerived`), the seventeen fields
of Va3 6.2.3, the nontriviality of the transfer, the quasi-compactness clause
and the nonconstancy of the tower are now all internal; the arguments that
remain are the source clauses [Va3, 3.2.3] and [Va3, 6.1.2] carried by the
production datum itself. -/
def honestM1WitnessCorrected :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  honestM1WitnessCorrectedDerived
    (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
      coverModel_isICM coverModel_connected)
    (baseTower_isNonconstant_ofPrimeToP X baseModel_isICM coverPresentation toBase_etale
      toBase_surjective coverModel_isICM coverModel_connected)

/-- **The public M1 endpoint, invoked at the corrected compact open subgroup over
the source-faithful prime-to-`p` carrier.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (GST 8.2.4's
preabelian transfer), whose anti-vacuity certificate is `HonestM1Witness`.

The witness fed to the public theorem `VasiuICM.actualTargetMSpine` is
`honestM1WitnessCorrected`: Va3 6.2.3's seventeen fields, the nontriviality of
the transfer, Va3 6.2.3's quasi-compactness clause and the nonconstancy of the
base compact-open tower are all internal to it. -/
theorem targetMConclusion_ofPrimeToP :
    TargetMConclusion
      (honestM1WitnessCorrected X baseModel_isICM coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected).input.toSpineInput :=
  actualTargetMSpine _

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularActualProduction.productionBaseModel_quasiCompact
#print axioms VasiuICM.StandardModularActualProduction.coarserLevelTower_isNonconstant
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrected
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofPrimeToP

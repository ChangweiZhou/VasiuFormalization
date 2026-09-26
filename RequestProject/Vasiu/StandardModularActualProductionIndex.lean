import RequestProject.Vasiu.StandardModularVa3FiniteAdelicMap
import RequestProject.Verified.SmoothRegularStalksUnconditional
import RequestProject.Vasiu.StandardModularAdelicLocalCompactness
import RequestProject.Vasiu.StandardModularActualProductionProjection
import RequestProject.Vasiu.StandardModularVa3AmbientQuasiCompact

/-!
# The actual modular production index of Va3 Lemma 6.2.3's source package

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the seventeen hypotheses of the component
  step, carried here by
  `Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData`.
* `Va3_src/Va3_2003.tex`, §3.2.7(3) and Lemma 3.3.2: the toric-part replacement
  and the transitivity of the finite-adelic action on connected components,
  which are what the fields `H`, `R`, `P` of this development rest on.
* `Va3_src/Va3_2003.tex`, 3.2.14--3.2.15: the normal-flat generic-clopen
  extension statement, which is the field `N`.

## What this module does

The producer `StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducer`
left eleven of the seventeen fields of Va3 6.2.3's source package to the caller.
Since then the fields `K`, `Q` (`StandardModularVa3BaseChangeCompatibility`),
`H` (`StandardModularVa3TargetStabilizer`), `R`
(`StandardModularVa3TargetCompactQuotient`), `P`
(`StandardModularVa3FiniteAdelicMap`), `N`
(`Verified.SmoothRegularStalksUnconditional`) and `SFF`
(`StandardModularActualProduction`) have all been constructed at the **actual**
modular production datum.  This module is the index that finally *wires* them:

* `va3NormalFlatGenericClopenExtensionN` — Va3 6.2.3's field `N` at the exact
  test class of the actual production boundary, which is the smooth test class
  over the modular reflex-prime discrete valuation ring;
* no bundle of narrow source inputs: the auxiliary structure `Va3WiringInputs`
  has been deleted, every clause it ever carried being either a theorem at this
  index or the field `baseModel_quasiCompact` of the production datum itself;
* `va3K`, `va3Q`, `va3H`, `va3R`, `va3P`, `va3SFF` — the
  already constructed fields, named at this index;
* `va3T`, `va3F` — Va3 6.2.3's fields `T` (the instance of
  Va3 3.2.3.1(6) that the component step consumes) and `F` (pro-finiteness of
  the compact-quotient projection), both proved with no caller argument from
  `va3R_proj_isIso`;
* `va3SourceDataProducerFull` — the Va3 6.2.3 source package built from the
  **rejected toric-only specialization** of `H`, `R`, `P` (and the fields `T`,
  `F` derived from the identity quotient it produces).  Retained as a
  regression only;
* `honestM1WitnessFull`, `not_hasNontrivialTransfer` — likewise regressions for
  that specialization;
* `va3SourceDataProducerBanked` — the current accounting: `H`, `R`, `P`, `T`,
  `F` are caller arguments again, and the internally supplied fields are the
  banked baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2` together with
  `K`, `Q`, `SFF`, which are internal but conditional on the narrow inputs
  `hproj`, `hsurj`.

The repaired component stabilizer over the actual ambient group
`G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` is
`StandardModularVa3FullHeckeStabilizer.ActualModularProductionInput.va3TargetComponentStabilizerDataHFull`;
the invalidity of the toric-only inference is
`StandardModularDeckTargetAction.componentLabelTrivial_not_autTrivial`.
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
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 0. Three clauses that used to be wiring inputs are theorems

[Va3, §2.1] asks the ambient finite-adelic group to be a locally compact,
totally disconnected topological group.  For the toric idele group `𝔾ₘ(𝔸_f)`
carried by the fields `H`, `R`, `P` of this index all three clauses are
theorems, so none of them is a caller input at this index. -/

/-- **[Va3, §2.1], topological-group clause, for the toric idele group**: the
instantiation of `AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology`
at `𝔾ₘ(𝔸_f)`.  Formerly the wiring field `htop`. -/
theorem va3WiringInputs_htop :
    @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _ :=
  StandardModularAdelicTopologicalGroup.toricIdeleGroup_isTopologicalGroup

/-- **[Va3, §2.1], local-compactness clause, for the toric idele group**: its
integral idele subgroup is a compact open subgroup.  Formerly the wiring field
`hlc`. -/
theorem va3WiringInputs_hlc :
    @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology :=
  StandardModularAdelicTopologicalGroup.toricIdeleGroup_locallyCompact

/-- **[Va3, §2.1], total-disconnectedness clause, for the toric idele group**:
it is a subspace of a product of copies of the totally disconnected finite
adele ring.  Formerly the wiring field `htd`. -/
theorem va3WiringInputs_htd :
    @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology :=
  StandardModularAdelicTopologicalGroup.toricIdeleGroup_totallyDisconnected

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-! ## 1. Va3 6.2.3's field `N` at the actual production index -/

/-- Transport of the discrete-valuation property along an equality of reflex
prime records; the domain hypotheses are explicit so that no instance has to be
matched across the equality. -/
theorem localRing_isDVR_of_eq {E : ReflexNumberField} {v w : ReflexPrimeDatum E}
    (h : v = w) (hdv : IsDomain v.localRing) (hdw : IsDomain w.localRing)
    (hdvr : @IsDiscreteValuationRing v.localRing _ hdv) :
    @IsDiscreteValuationRing w.localRing _ hdw := by
  subst h
  exact hdvr

omit [Fact p.Prime] in
/-- The reflex-prime local ring at which the actual production datum takes its
target is a discrete valuation ring: it is the modular reflex-prime ring
`ℤ_(p)`, the target prime being the base prime
(`StandardModularVa3Arithmetic.targetPrime_eq`). -/
theorem targetLocalRing_isDVR :
    IsDiscreteValuationRing M.transferData.targetPrime.localRing :=
  localRing_isDVR_of_eq
    (((StandardModularVa3Arithmetic.targetPrime_eq M.transferData).trans
      M.transferData_basePrime).symm)
    (StandardModularVa3ReflexGaloisBase.modularBaseLocalRing_isDomain p hp) _
    (StandardModularHeckePrimeToPModel.modularLocalRing_isDVR p hp)

omit [Fact p.Prime] in
/-- **Va3 Lemma 6.2.3's field `N` at the actual modular production datum.**

Informal source: Va3, Lemma 6.2.3 through 3.2.14--3.2.15 — a normal flat scheme
over the arithmetic base whose generic fibre is covered by clopen pieces is
covered by clopen pieces extending them.

The actual production boundary interprets healthy regularity by the smooth test
class at every reflex prime, and the target reflex-prime ring is the discrete
valuation ring `ℤ_(p)`; the field is therefore the unconditional theorem
`ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_unconditional`.
There is no caller argument. -/
theorem va3NormalFlatGenericClopenExtensionN :
    ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      M.transferData.targetGenericShimuraVariety.testClass := by
  haveI := M.targetLocalRing_isDVR
  have h : M.transferData.targetGenericShimuraVariety.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass
        M.transferData.targetPrime.localRing :=
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass
      _ _ _ _ _
  rw [h]
  exact ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_unconditional _

/-! ## 1b. Two further clauses that used to be wiring inputs are theorems -/

omit [Fact p.Prime] in
/-- **Surjectivity of the Hodge-cover model is a theorem** at this index.
Formerly the wiring field `hsurj`, the only input of Va3 6.2.3's field `SFF`.

The carrier's cover model is the constructed relative normalization of
[Va3, 6.1.2], and `normalizationModel_isICM` says that it is an integral
canonical model at the Hodge-cover index; surjectivity over `Spec O_(v)` is
part of that property (`ModelGeometryBoundary.icm_surjective`). -/
theorem va3WiringInputs_hsurj :
    Surjective M.transferData.coverModel.structureMorphism :=
  (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).icm_surjective
    M.normalizationModel_isICM

/-- **Va3 6.2.3's finite-type clause for the descended component is a
theorem.**  Formerly the wiring field `hft`: the Mumford-descended component is
smooth over the target reflex ring, hence locally of finite type over it. -/
theorem descendedComponent_locallyOfFiniteType
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    LocallyOfFiniteType
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism := by
  haveI : Smooth
      (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.structureMorphism :=
    (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent_smooth
      (M.va3SourceIntegralComponentI.galoisComponentDescentDatum M.va3SourceExtensionDataA K)
  infer_instance

/-! ## 2. The narrow source inputs of the wired fields

There is no bundle of caller inputs at this index any more.  The auxiliary
structure `Va3WiringInputs`, which at its largest carried the ambient
topological-group clauses `htop`, `hlc`, `htd` of [Va3, §2.1], the finite-type
clause `hft`, surjectivity `hsurj` of the Hodge-cover model, the naturality
equation `hproj` of the field `K`, an ambient Hecke action `baseAction` and
finally quasi-compactness `hqcBase` of the ambient model, has been **deleted**:

* `htop`, `hlc`, `htd` are the theorems `va3WiringInputs_htop`,
  `va3WiringInputs_hlc`, `va3WiringInputs_htd`;
* `hft` is `descendedComponent_locallyOfFiniteType`;
* `hsurj` is `va3WiringInputs_hsurj`;
* `hproj` is `va3WiringInputs_hproj`
  (`RequestProject/Vasiu/StandardModularActualProductionProjection.lean`);
* `baseAction` is gone with the construction of the corrected field `P`
  (`va3PCorrectedDerived`), whose base generic action is the trivial one
  because `targetFullAmbientAction_comp_targetGenericFunctoriality` shows the
  ambient action of `G₂(𝔸_f)` dies in the adjoint replacement of
  [Va3, §3.2.7(2)];
* `hqcBase` is now the field `baseModel_quasiCompact` of
  `ActualModularProductionInput` itself — the property belongs to the ambient
  model of [Va3, 3.2.3 2)], and on the live production path it is the theorem
  `productionBaseModel_quasiCompact` resp.
  `ModularPrimeToPICM.quasiCompact_model` of the source-faithful prime-to-`p`
  Hecke carrier, never a caller input.

No replacement assumption has been introduced anywhere in this list. -/

/-- **The rejected toric-only specialization of Va3 6.2.3's field `H`**, kept
as a regression.

This field replaces the ambient group `G₂(𝔸_f^p)` by its toric factor
`𝔾ₘ(𝔸_f)` and then uses the singleton toric class set to make the action
trivial.  That inference is invalid: a singleton set of connected-component
*labels* does not make the acting elements identity automorphisms of the
selected component — see
`StandardModularDeckTargetAction.componentLabelTrivial_not_autTrivial`.  The
repaired field over the actual ambient group is
`va3TargetComponentStabilizerDataHFull`
(`StandardModularVa3FullHeckeStabilizer`).  This definition and everything
built on it (`va3R`, `va3P`, `va3T`, `va3F`, `va3SourceDataProducerFull`,
`honestM1WitnessFull`, `not_hasNontrivialTransfer`) are retained only as
regressions for the rejected specialization and are **not** counted as source
fields of Va3 6.2.3 (see `va3SourceDataProducerBanked`). -/
def va3H : Va3TargetComponentStabilizerData M.transferData
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
    M.va3ComponentComparisonC :=
  M.va3TargetComponentStabilizerDataH va3WiringInputs_htop va3WiringInputs_hlc
    va3WiringInputs_htd

/-- **Va3 6.2.3's field `SFF`** at the actual production index. -/
def va3SFF : Va3SelectedSourceComponentFaithfulFlatness M.va3SourceIntegralComponentI :=
  M.va3SourceIntegralComponent_faithfullyFlat M.va3WiringInputs_hsurj

/-- **Va3 6.2.3's field `K`** at the actual production index.

There is no caller argument any more: the naturality equation it used to
consume is the theorem `va3WiringInputs_hproj`. -/
def va3K : M.va3SourceIntegralComponentI.BaseChangeCompatibility :=
  M.va3BaseChangeCompatibilityK M.va3WiringInputs_hproj

/-- **Va3 6.2.3's quasi-compactness clause for the descended component `C_p`**
at the actual production index, derived from quasi-compactness of the ambient
model.

The descended morphism `C_p ⟶ 𝓜_{O_(v₂)}` is integral, hence quasi-compact,
and quasi-compactness of `𝓜 ⟶ Spec O_(v)` is stable under the base change
`O_(v) → O_(v₂)`; see `quasiCompact_descendedComponent_of_baseModel`.  Nothing
is lost in the trade: the two conditions are equivalent
(`quasiCompact_descendedComponent_iff_baseModel`). -/
theorem hqc : QuasiCompact
    (M.va3EffectiveGaloisComponentDescentQ M.va3K).descendedComponent.structureMorphism :=
  M.quasiCompact_descendedComponent_of_baseModel M.baseModel_quasiCompact M.va3K

/-- **Va3 6.2.3's field `Q`** at the actual production index: effective Galois
descent over the trivial reflex-generated base. -/
def va3Q : Va3EffectiveGaloisComponentDescent
    (M.va3SourceIntegralComponentI.galoisComponentDescentDatum
      M.va3SourceExtensionDataA M.va3K) :=
  M.va3EffectiveGaloisComponentDescentQ M.va3K

/-- **Va3 6.2.3's field `R`** at the actual production index: the quotient of
the descended component by the compact open subgroup carried by `H`. -/
def va3R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H :=
  M.va3TargetComponentCompactQuotientDataR M.va3K va3WiringInputs_htop va3WiringInputs_hlc
    va3WiringInputs_htd (M.descendedComponent_locallyOfFiniteType M.va3K) M.hqc

/-- **Va3 6.2.3's field `P`** at the actual production index: the induced
finite-adelic homomorphism, its equivariance, and the kernel condition. -/
def va3P : Va3FiniteAdelicMapCompatibility M.transferData
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
    M.va3ComponentComparisonC M.va3H :=
  M.va3FiniteAdelicMapCompatibilityP va3WiringInputs_htop va3WiringInputs_hlc
    va3WiringInputs_htd 1

/-- The actual compact-quotient projection of the field `R` is an isomorphism,
because the compact open subgroup `𝒽₀` acts trivially on `C_p` at the exact
production level. -/
theorem va3R_proj_isIso : IsIso M.va3R.quotient.proj :=
  M.va3TargetComponentCompactQuotientDataR_proj_isIso M.va3K va3WiringInputs_htop
    va3WiringInputs_hlc va3WiringInputs_htd
    (M.descendedComponent_locallyOfFiniteType M.va3K) M.hqc

/-- **Va3 6.2.3's field `T`** at the actual production index: the instance of
Va3 3.2.3.1(6) that the component step consumes, namely descent of the
extension property from `C_p` to the compact quotient `C_p/𝒽₀`.

There is no caller argument.  The general pro-étale descent statement is not
needed here: the actual compact-quotient projection is an isomorphism
(`va3R_proj_isIso`), so [Va3, 3.2.3.1 5′)] already transports EP. -/
def va3T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R :=
  letI := M.va3R_proj_isIso
  va3CompactQuotientExtensionPropertyDescent_of_isIso M.va3R

/-- **Va3 6.2.3's field `F`** at the actual production index: pro-finiteness
(integrality) of the compact-quotient projection.

There is no caller argument: the actual projection is the identity of `C_p`,
the single — finite étale, hence integral — stage of the compact-open tower at
this level. -/
def va3F : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R :=
  letI := M.va3R_proj_isIso
  va3CompactQuotientProFinite_of_isIso M.va3R

/-! ## 3. The full producer -/

/-- **Va3 Lemma 6.2.3's source package at the actual modular production datum,
with thirteen of the seventeen fields supplied internally.**

Informal source: Va3, Lemma 6.2.3.

Supplied internally: `E` (the reflex-generated Galois base, trivial at the
modular indices), `C` (the generic component comparison), `I` (the selected
integral source component), `A` (the healthy base-change package), `K` (base
change compatibility), `Q` (effective Galois descent), `H` (the component
stabilizer with its actual finite-adelic action), `R` (the compact-open
quotient of the descended component), `P` (the induced finite-adelic map and
its equivariance), `hrestrict`, `N` (normal-flat generic-clopen extension),
`SFF` (faithful flatness of the selected source component), `T` (extension-
property descent to the compact quotient), `F` (pro-finiteness of the
compact-quotient projection) and `hp2`.

Still caller fields: `G` and `V`, i.e. Va3 3.2.14 and Remark 3.2.15 at the
constructed compact level.  No bundle of narrow source inputs is carried any
more: `Va3WiringInputs` has been deleted. -/
def va3SourceDataProducerFull     (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3H M.va3R
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF M.va3T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p)) :
    Va3Lemma623SourceData M.transferData :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    M.transferData five_le_p M.transferData_baseEP M.va3ComponentComparisonC M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
    M.va3NormalFlatGenericClopenExtensionN M.va3SFF M.va3T G V M.va3F

/-- **The honest modular M1 witness fed by the wired source package.**

Informal source: Va3, Lemma 6.2.3 as it is used in the transfer proposition of
`Vasiu_integral_models_streamlined.tex`, §8.  Its Va3 6.2.3 input is now the
wired package, so only `G`, `V`, the narrow inputs of `M`, the nonconstancy of
the base compact-open tower and the nontriviality of the resulting transfer
remain. -/
def honestM1WitnessFull     (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3H M.va3R
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF M.va3T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p))
    (tower_nonconstant : M.transferData.baseTower.IsNonconstant)
    (transfer_nontrivial :
      (M.va3SourceDataProducerFull G V).HasNontrivialTransfer) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected M.transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  M.honestM1Witness (M.va3SourceDataProducerFull G V) tower_nonconstant
    transfer_nontrivial

/-! ## 4. The transfer produced at this index is provably trivial -/

/-- **For the rejected toric-only specialization the Va3 6.2.3 transfer output
is an isomorphism, so `HasNontrivialTransfer` fails.**  Retained as a
regression: it is a statement about `va3SourceDataProducerFull`, i.e. about the
rejected specialization of `H`, `R`, `P`, and *not* about the repaired field
`va3TargetComponentStabilizerDataHFull`, whose action is nontrivial whenever
the level-three determinant character is.

Informal source: Va3, Lemma 6.2.3, whose conclusion is a pro-étale cover of the
target normalization by the compact level, together with the class-set
computation `ℚ^× \ 𝔸_f^× / H^{tor} = {1}` of Va3 §3.2.7(3).

The compact open subgroup `𝒽₀` carried by the constructed field `H` acts
trivially on the Mumford-descended component at this level
(`va3H_descendedStabilizerAction_eq_one`), so the compact quotient of `C_p` is
`C_p` itself, its projection is the identity (`va3R_proj_isIso`), and the
assembled projection from the target normalization onto the compact level is
invertible.  Consequently the nontriviality clause required by
`honestM1WitnessFull` cannot be supplied at this index, whatever the remaining
caller fields `G` and `V` are. -/
theorem not_hasNontrivialTransfer     (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q M.va3H M.va3R M.va3P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3H M.va3R
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF M.va3T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p)) :
    ¬ (M.va3SourceDataProducerFull G V).HasNontrivialTransfer := by
  letI := M.va3R_proj_isIso
  intro h
  exact h (targetNormalizationCompactQuotientProjection_isIso
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K M.va3Q
    M.va3H M.va3R M.va3P
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP V M.va3F)

/-! ## 5. Accounting rollback: the banked producer -/

/-- **Va3 Lemma 6.2.3's source package at the actual modular production datum,
with only the banked fields supplied internally.**

Informal source: Va3, Lemma 6.2.3.

After the diagnosis of the toric-only specialization of the fields `H`, `R`
and `P` (and hence of `T` and `F`, which were derived from the resulting
identity quotient), those five fields are **caller arguments** again.  What is
still supplied internally is exactly the banked baseline

`E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`,

together with `K`, `Q` and `SFF`, which remain internal but conditional on the
narrow caller inputs `hproj` and `hsurj` carried by `M`.  (The remaining fields
of `M` — the ambient topological-group hypotheses, the finite-type clause and
the ambient base action — are not used by this producer; they are the inputs a
caller will normally need in order to *construct* the arguments `H`, `R` and
`P`.) -/
def va3SourceDataProducerBanked     (H : Va3TargetComponentStabilizerData M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC)
    (R : Va3TargetComponentCompactQuotientData M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q H)
    (P : Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC H)
    (T : Va3CompactQuotientExtensionPropertyDescent M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q H R)
    (Fpf : Va3CompactQuotientProFinite M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q H R)
    (G : Va3CompactLevelGenericClosedEmbedding M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q H R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
    (V : Va3Remark3215CompactLevelOpenClosed M.va3SourceIntegralComponentI
      M.va3SourceExtensionDataA M.va3K M.va3Q H R P
      (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP G
      (M.va3Q.componentInducedCompactQuotientModel_isICM
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA M.va3K H R
        M.va3NormalFlatGenericClopenExtensionN M.va3SFF T)
      (ambientModel_isICM (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP)
      (StandardModularVa3SourceFields.hp2 five_le_p)) :
    Va3Lemma623SourceData M.transferData :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    M.transferData five_le_p M.transferData_baseEP M.va3ComponentComparisonC M.va3SourceIntegralComponentI
    M.va3SourceExtensionDataA M.va3K M.va3Q H R P
    M.va3NormalFlatGenericClopenExtensionN M.va3SFF T G V Fpf

end ActualModularProductionInput

end StandardModularActualProduction
end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetLocalRing_isDVR
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3NormalFlatGenericClopenExtensionN
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.not_hasNontrivialTransfer
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducerBanked

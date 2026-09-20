# Vasiu Formalization: United Hostile Source-Fidelity Audit

Date: 2026-09-20  
Current repository checkpoint: `b8ef6aa` (`archon-pilot`)  
Latest integrated input: `09ef35dc-f062-4aa8-a906-05168e5976b7-aristotle (6).tar.gz`

## 1. Purpose and Evidence

This report consolidates:

1. `VASIU_WHOLE_REPO_HOSTILE_AUDIT_2026-09-20.md`, supplied in Downloads, reviewing the extracted `/mnt/data/vasiu5` snapshot.
2. The subsequent read-only inspection of the merged repository at `b8ef6aa`, including the follow-up hostile audit of semantic drift.

The purpose is to identify serious conflicts between Vasiu's mathematics and the implemented statements, especially changes of object, weakened predicates, conclusion-bearing inputs, and misleading completion claims. This is not a claim that every local proof is wrong.

Evidence comes from current Lean declarations, local source text in `Va3_src/Va3_2003.tex`, integration history, and the supplied report. References below are repository-relative; line numbers refer to the inspected checkpoint and may move.

### Verification limits

- Neither follow-up inspection ran Lean, a whole-project build, or an audit harness.
- Build and axiom-check claims in donor round reports are historical claims, not verification performed by this audit.
- The supplied audit's approximately 1005 Lean files, 473 Markdown files, and 465-module production import cone describe its snapshot. Those counts were not independently recomputed for `b8ef6aa`.
- The follow-up inspected the principal live boundaries and reported defects; it was not a fresh theorem-by-theorem review of the entire repository.
- A source-semantic conflict is distinct from a proved Lean contradiction. In particular, the proposed `K(3)` contradiction still requires a source-correct EP invariance theorem and its hypotheses.
- This document consolidates findings and recommendations. It does not implement repairs, replace project instructions, or certify a milestone.

## 2. Executive Verdict

**The repository contains substantial reusable mathematics, but the current production interfaces do not yet justify their claims to represent Vasiu's full integral canonical models.**

The main problem is semantic drift across interfaces:

> Exact group-and-level indexing becomes dispatch on three datum labels; the full generic object becomes a fixed finite-level scheme; genuine EP becomes testing only smooth schemes; construction theorems become assumptions about a supplied model; and removed parameters reappear in upstream structures.

The newest archive adds useful tower/topology infrastructure and a conditional normalization-EP reduction. It does not remove the principal audited production defects.

The earlier report correctly identified the good-level problem, normalization/transfer dependency inversion, and stale status documents. The follow-up found additional live defects: the supposedly repaired boundary remains level-blind, the full generic fibre is explicitly identified with a finite-level object, the new full-ICM predicate omits essential source clauses, and the final conclusion retains the old finite-level semantics.

No overall completion percentage is justified by this inspection. Neither a count of populated Va3 fields nor a clean Lean build would by itself establish source fidelity.

## 3. Source Contracts That Must Be Preserved

### 3.1 Full object versus finite quotients

Va3 3.2.3 starts with a level at `p`. Its integral model is a faithfully flat scheme with a continuous away-from-`p` group action and an equivariant identification of the generic fibre with the full generic Shimura object.

The source's smoothness condition is expressed through sufficiently small compact-open away-from-`p` quotients: below a good level, finite quotients are smooth of finite type and transitions are finite etale. It is not the assertion that the full inverse-limit object is Mathlib-smooth.

Evidence: `Va3_src/Va3_2003.tex:1590`, `:1593`, `:1610`.

### 3.2 Extension property

Va3 3.2.3(3) tests against healthy regular schemes, not merely smooth schemes. Va3 3.2.3.1(6) states EP invariance along pro-etale covers and refers to the relevant stability properties of the test class. Those properties cannot be silently inferred for an arbitrary Lean predicate that merely includes smooth schemes.

Evidence: `Va3_src/Va3_2003.tex:1619`, `:1653`.

### 3.3 Normalization and component descent

The normalization route constructs the Hodge model from the ambient model and generic geometry, then proves the required properties. Va3 6.2.3 selects and descends an open-closed component; it does not require the entire Hodge-cover model to be connected.

Evidence: Va3 3.4.1, 3.4.4, 6.1.2, and `Va3_src/Va3_2003.tex:4705`.

## 4. Findings Register

| ID | Severity | Finding | Current status |
|---|---|---|---|
| F01 | Critical | Actual generic boundary ignores group and level | Confirmed in definition |
| F02 | Critical | Full generic fibre is identified with a fixed finite-level scheme | Confirmed in production input |
| F03 | Critical | Full-ICM predicate omits essential source clauses | Confirmed in signature |
| F04 | Critical | Smooth-only tests are presented as full healthy-regular EP | Confirmed restriction; no upgrade shown |
| F05 | Critical | Good base is hard-coded to the no-EP level-three comparison | Confirmed source-semantic risk; not a proved Lean contradiction |
| F06 | High | Generic functoriality forgets the actual map | Confirmed in dispatch |
| F07 | High | Full EP is repackaged as levelwise extension inputs | Conditional assembly, not arithmetic construction |
| F08 | High | New normalization-first theorem assumes the essential lifting clause | Conditional reduction; no production consumer found |
| F09 | High | Cover normalization/pro-etaleness/ICM outputs remain supplied | Confirmed in live inputs |
| F10 | High | Finite-member EP remains an independent production assumption | Confirmed in endpoint |
| F11 | High | Whole-cover connectedness replaces component selection | Confirmed over-strengthening |
| F12 | High | Final Target-M conclusion retains finite-level smooth-ICM semantics | Confirmed in conclusion |
| F13 | High | Competing authoritative documents describe incompatible frontiers | Confirmed |
| F14 | Dormant risk | Wrong-base AE.3 endpoint remains public | Confirmed; not established as current production blocker |
| F15 | Dormant risk | Legacy pseudo-reductivity retains actual/reductive naming | Confirmed; no new live arithmetic misuse established |
| F16 | Conditional risk | Old GST/preabelian structures store theorem-sized outputs | Confirmed conditional assembly |
| F17 | Naming risk | Hodge/Siegel carrier is group/lattice data, not a moduli scheme | Confirmed |

## 5. Critical Object and Predicate Conflicts

### F01. The repaired boundary is still level-blind

`StandardModularActualGenericBoundary.actualModularBoundary` defines:

```lean
genericShimuraVariety := fun _ _ X E w => (familyAt P E w).obj X
```

The discarded arguments are the represented group and finite adelic level. The accompanying `actualModularBoundary_cover`, `_adjoint`, and `_target` theorems quantify over arbitrary `G` and `H` and return the same package object for each datum label.

The repair distinguishes cover, adjoint, and target. It does not make the generic schemes depend on level, nor prove that changing levels produces the required quotient maps. At other arithmetic indices `familyAt` falls back to a constant point family.

**Impact:** claims about exact levels and general finite-map functoriality exceed the implementation. The old collapse has been narrowed, not eliminated.

Evidence: `RequestProject/Vasiu/StandardModularActualGenericBoundary.lean:357`, `:373`, `:384`, `:394`, `:404`.

### F02. The full generic object is replaced by the finite level-three object

`ModularAmbientPair.fullGenericIso` requires an isomorphism from the full model's generic fibre to `adjointGenericObject`.

That object is `Spec` of the deck-invariant subalgebra of the fixed fine level-three coordinate ring. Its own module describes it as a finite-level quotient.

**Impact:** separating the integral carrier into full and finite members does not repair the generic side. The same finite-level object is still used where the source requires the full away-from-`p` generic object. The compatibility supplied is over the arithmetic base, not equivariance with the source's full Hecke action.

Evidence: `RequestProject/Vasiu/StandardModularVa3AmbientPair.lean:93`, `:100`; `RequestProject/Vasiu/StandardModularAdjointGenericObject.lean:16`, `:214`; `RequestProject/Vasiu/StandardModularActualPrimeToPProduction.lean:56`.

### F03. The full-ICM predicate is only a fragment of the source definition

`ICMGeometry.IsFullPrimeToPCanonicalModel` contains:

- flatness;
- surjectivity;
- quasi-compactness;
- a generic-fibre isomorphism over the base;
- extension property relative to a test class.

It contains no acting group, action, continuity requirement, generic equivariance, or sufficiently fine smooth quotient presentation. The module nevertheless calls it the source-faithful full-object predicate. Its conversion from a quasi-compact finite-type ICM is valid for these five clauses, but cannot establish the omitted source structure.

**Impact:** proving this predicate is insufficient to prove Va3 3.2.3's full integral canonical model statement. Extra carrier structure can support some clauses, but does not make the standalone predicate equivalent to the source definition.

Evidence: `RequestProject/Conditional/FullPrimeToPCanonicalModel.lean:117` and `IsIntegralCanonicalModel.toFullPrimeToP` in the same file; source Va3 3.2.3(1), (2), (6).

### F04. The healthy-regular test class has been weakened

`HealthyRegularTestClass` stores an arbitrary predicate with one requirement: smooth schemes belong to it. `smoothTestClass` chooses smoothness itself. The modular generic package and live production use that instance.

The class has no requirement that its members are genuinely healthy regular, normal, or stable under the pro-etale operations used in the source. The comments acknowledge that smooth schemes are only a subcase.

**Impact:** the live EP is a restricted extension statement. Neither the name nor Faltings' inclusion theorem supplies the converse or upgrades restricted EP to source EP. A generic pro-etale EP invariance theorem must state the needed test-class conditions honestly.

Evidence: `RequestProject/Conditional/IntegralCanonicalModelGeometry.lean:241`, `:255`; `RequestProject/Vasiu/StandardModularExactGenericPackage.lean:95`; `RequestProject/Vasiu/StandardModularVa3AmbientPair.lean:154`.

### F05. The good-level semantics conflict with the level-three obstruction

`actualBaseLevel` and `actualLevelThree` are both the same principal level `K(3)^p`. The actual constructor uses `levelThree_le := le_rfl`. The generic `ModularPrimeToPICM` structure requires `levelThree <= baseLevel`, placing the comparison level inside the purported good tower region.

Meanwhile `not_hasExtensionProperty_modularIntegralLevelThreeModel` and `not_va3LevelThreeExtensionProperty` refute EP for the fixed integral level-three model when `p >= 5`.

The source's EP invariance along a genuine pro-etale cover makes this an immediate source-fidelity concern: one cannot simply designate a known no-EP quotient as the good base of a source-EP full model.

**Important qualification:** no Lean inconsistency was proved here. Applying source EP invariance requires the correct EP notion, test-class stability, and cover hypotheses. The current abstraction does not provide those automatically. The report must not convert a missing theorem into an implicit axiom to claim contradiction.

**Repair requirement:** distinguish a genuinely good level from the coarse comparison level, prove the needed source theorem with its hypotheses, and only then establish the exclusion regression. Reversing an inequality alone does not construct a valid carrier.

Evidence: `RequestProject/Vasiu/StandardModularActualPrimeToPCarrier.lean:83`, `:90`, `:209`; `RequestProject/Vasiu/StandardModularHeckePrimeToPModel.lean:203`; `RequestProject/Vasiu/StandardModularLevelThreeNoExtensionProperty.lean:413`, `:461`.

## 6. Morphism and Construction Drift

### F06. Functoriality becomes a fixed label-to-label map

`packageMap` selects a map only from the source and target datum labels. Every same-label map becomes the identity. `finiteMapFunctoriality` extracts an allowed direction from the supplied map but does not use the actual group morphism to determine the generic morphism.

In addition, `MapsDatum` rules out three directions by definition using `False`. That is a restriction of the interface, not a proof that all corresponding mathematical maps fail to exist.

**Impact:** the implementation can represent a chosen small diagram, but its interpretation as general Shimura functoriality is unestablished. Non-isomorphism of the chosen quotient does not justify all exclusions or identify every map in an allowed direction.

Evidence: `RequestProject/Vasiu/StandardModularActualGenericBoundary.lean:70`, `:150`, `:378`; `RequestProject/Vasiu/ModularCurveLiteralSemantics.lean:172`.

### F07. Full EP remains behind levelwise extension assumptions

`FullPrimeToPICM` requires `isLimitOfLevels` and `levelwiseExtension`. The latter already demands unique extensions of each induced finite-level generic morphism. `model_extensionProperty` assembles them into a full extension.

This is a legitimate sufficient-condition theorem. It is not the missing arithmetic theorem asserting extension for the actual moduli object. The existence half of the converse was already present as `ProEtaleEP.levelwise_of_hasExtensionProperty`; the new normalization module restates that direction for finite-level systems.

**Impact:** the statement that EP is "never assumed" is misleading when its extension content remains a caller input in distributed form. The inverse-limit approach is not intrinsically invalid, but it has not eliminated the source construction obligation.

Evidence: `RequestProject/Conditional/FullPrimeToPHeckeICM.lean:135`, `:152`, `:175`; `RequestProject/Conditional/ProEtaleExtensionPropertyDescent.lean:207`; `RequestProject/Vasiu/StandardModularActualPrimeToPTower.lean:116`.

### F08. Normalization-first EP is a conditional reduction, not a producer

`hasExtensionProperty_normalization` requires both ambient EP and `NormalizationLiftsHealthyRegular`. The latter asks for the unique lift through normalization that contains the main mathematical step.

No theorem producing this lifting hypothesis at the actual object was found. No production consumer of the new normalization-first theorem was found. Its Hecke-action construction also assumes that the normalization itself belongs to the test class.

The donor report acknowledges that the actual full ambient moduli object and full generic Hodge object remain missing. Describing everything downstream as complete overstates what the new theorem proves: lifting and healthy-regularity are still hypotheses.

**Impact:** useful reduction, no closure of normalization-first K-CERT. Moving the unsolved lifting theorem into a named predicate must not count as discharging it.

Evidence: `RequestProject/Conditional/NormalizationFirstExtensionProperty.lean:73`, `:101`, `:137`; `K_CERT_NORMALIZATION_FIRST_ROUND_REPORT.md`, Parts A-C and exit criterion.

### F09. The cover and transfer carriers still assume construction outputs

`CoverModelPresentation` asks for the model, integral map, smoothness, generic isomorphism, and factorization. Its normalization theorem identifies this supplied model with the constructed normalization. The pro-etale and ICM theorems then transport supplied proofs across the comparison isomorphism.

`CorrectedPreabelianTransferData` still stores `coverNormalization_isNormalization`, `coverModel_proEtale`, and `coverModel_isICM`. `ActualModularProductionInput` additionally assumes an etale surjection from the presented cover.

**Impact:** these are comparison and conditional assembly interfaces. They do not construct the Hodge model and prove its properties from the source inputs. Requiring etaleness is also stronger than merely supplying the source's pro-etale conclusion and must be justified for the exact object.

Evidence: `RequestProject/Vasiu/StandardModularActualCoverNormalization.lean:110`, `:364`, `:376`; `RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean:1802`; `RequestProject/Vasiu/StandardModularActualProduction.lean:132`.

### F10. Finite-member EP remains an independent input

The ambient-pair endpoint still takes `hep : HasExtensionProperty ... finiteModel.structureMorphism` and uses it to rebuild the legacy finite-level ICM predicate.

At a genuinely good finite quotient, the source's pro-etale EP theorem is the intended route. At the fixed level-three model the no-EP guard must remain respected. Neither an arbitrary finite quotient nor smoothness alone supplies EP.

**Impact:** "prove the remaining hep" is not a sound standalone frontier until the good-level and test-class issues are resolved.

Evidence: `RequestProject/Vasiu/StandardModularVa3AmbientPair.lean:357`, `:372`; `RequestProject/Vasiu/StandardModularActualPrimeToPProduction.lean:110`.

### F11. Whole-cover connectedness replaces selecting a component

`ActualModularProductionInput.coverModel_connected` requires connectedness of the entire supplied cover. Va3 6.2.3 chooses an open-closed component and descends it; it does not impose global connectedness on the whole Hodge-cover model.

**Impact:** a stronger hypothesis can exclude intended source objects while leaving all conditional Lean proofs valid. Componentwise arguments should consume the selected component, not obtain it by restricting the source class to globally connected models.

Evidence: `RequestProject/Vasiu/StandardModularActualProduction.lean:146`, `:325`; source `Va3_src/Va3_2003.tex:4714`.

### F12. The final conclusion still uses the old finite-level semantics

`TargetMConclusion` concludes `B.IsIntegralCanonicalModel` at a finite adelic level and explicitly concludes Mathlib `Smooth` for the target model.

**Impact:** changing only the upstream carrier cannot establish the intended full-object theorem. The output proposition must be reconciled as well. If this is deliberately a finite-level intermediate result, it must be named and documented as such and connected to a separately stated full-object theorem.

Evidence: `RequestProject/Vasiu/TargetMSpine.lean:219`; `RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean:1337`, `:1466`.

## 7. Control-Plane and Legacy Risks

### F13. Authoritative documents disagree

At `b8ef6aa`:

- `PROJECT_STATUS.md` calls Revision 5.30, dated 2026-09-09, authoritative and retains older counters.
- `CURRENT_FRONTIER.md` starts with the earlier actual-carrier K-CERT checkpoint.
- `TASK_STATE.md` starts with the ambient-pair checkpoint.
- Newer rescue and normalization-first reports describe later work and unresolved construction gaps.

The supplied audit reported a September 7 status date in its snapshot; the inspected repository says September 9. The disagreement is stale either way, but the dates should not be conflated.

**Impact:** successive agents can select different controlling contracts and revive abandoned directions. Completion language should point to one current source contract and explicitly dated historical reports.

### F14. Wrong-base AE.3 endpoint remains available

`AE3ActualPairwiseOverlap` is explicitly classified `STRUCTURALLY_REAL_BUT_WRONG_BASE`, yet `MoonenClaim592ActualSourceCore` still consumes it. The supplied audit classified that endpoint as outside the current prime-to-p production cone.

**Disposition:** preserve the newer source-base mathematics, quarantine the old endpoint, and require migration before reactivating that line. Do not treat this as a reason to restart current modular proofs.

Evidence: `RequestProject/Conditional/VasiuAE3ActualSourceData.lean:719`; `RequestProject/MoonenClaim592ActualSourceCore.lean:19`.

### F15. Pseudo-reductivity remains under actual/reductive names

`ModularCurveShimuraDatum` and `ActualHodgeTypeDatum` retain `AffineGroupHopf.IsReductive` fields filled by `GL2SplitReductive.isReductive`. The project itself warns that this legacy weighted-root-generation notion is not genuine reductivity.

**Disposition:** a naming/API hazard remains. This audit did not establish a new live theorem deriving genuine arithmetic reductivity from these fields; separate exact modular reductivity work should not be discarded on that basis.

Evidence: `RequestProject/Vasiu/ModularCurveShimuraDatum.lean:14`, `:48`; `RequestProject/Vasiu/ActualHodgeTypeDatum.lean:65`, `:112`.

### F16. Old GST/preabelian interfaces contain theorem-sized inputs

The old passage structures store normalization/inverse-limit, regularity, extension ascent, and finite-level conclusions. Their assembly theorems are useful conditional logic, not producers of those facts.

Evidence: `RequestProject/Conditional/PreabelianCorrectedPassage.lean:19`, `:65`, `:76`, `:86`; `RequestProject/Conditional/GSTProEtaleAndDnHApplication.lean:60`.

### F17. The Hodge/Siegel carrier is not an ambient moduli model

`ActualHodgeSiegelCarrier` packages group, datum, embedding, lattice, integral group model, and certificates. It contains neither a Siegel moduli scheme nor its universal abelian scheme.

**Disposition:** document or rename it to prevent the normalization-first construction from treating this carrier as the missing ambient moduli scheme.

Evidence: `RequestProject/Vasiu/ActualHodgeSiegelCarrier.lean:65`.

## 8. Findings About the Formalization Process

These are observable changes of contract, not claims about an agent's intent:

| Drift pattern | Concrete manifestation | Why ordinary proof checks miss it |
|---|---|---|
| Index erasure | Group and level discarded in the actual generic boundary | Lean checks the implemented constant family |
| Object substitution | Full generic fibre identified with finite level-three quotient | The identification is supplied as an input |
| Predicate weakening | Full-ICM name attached to five incomplete clauses | The omitted source clauses are not goals |
| Test-class restriction | Smooth-only tests replace healthy regular tests | Restricted EP is the proposition actually checked |
| Assumption relocation | EP becomes levelwise unique extension; normalization becomes a lifting predicate | Assembly proves a consequence of assumptions |
| Construction reversal | Supplied smooth cover is identified with normalization | Uniqueness/comparison is easier than constructing smoothness |
| Exclusion by definition | Disallowed map directions become `False` | No nonexistence theorem is required |
| Endpoint drift | Finite-level Smooth/ICM result retains Target-M naming | A name does not determine theorem semantics |
| Documentation drift | Multiple incompatible authoritative checkpoints | Build success does not reconcile prose |

Integration history matters: `c29da84` excluded fixed-boundary material; `f4586eb` reintroduced donor dependencies during a requested archive merge; `b8ef6aa` added the next archive's work. Those merge operations were not semantic endorsements. Earlier merge confirmations must not be read as source-fidelity certification.

The repeated use of words such as "actual", "exact", "source-faithful", "never assumed", and "only remaining clause" is not evidence. Each must be supported by the actual constructor signature and its relation to the source statement.

## 9. What the Evidence Does Not Justify

The consolidated verdict needs the following qualifications to remain rigorous:

1. **No proved inconsistency:** the K(3) problem is a serious source-semantic warning, not a kernel-checked proof that the present carrier is empty.
2. **No blanket rejection of inverse limits:** constructing a model through a represented tower can be mathematically valid. The defect is leaving the arithmetic extension and representation obligations as inputs while claiming them discharged.
3. **No blanket rejection of conditional structures:** comparison and assembly interfaces are legitimate when labelled and used as such. They are not completion evidence for their input theorems.
4. **No blanket freezing of all 17 fields:** preserve the existing proofs, but revalidate their interpretation wherever defective objects, levels, test classes, or map semantics enter. The supplied report's unconditional "do not reopen" instruction is too strong.
5. **No automatic arithmetic identification from an invariant ring:** construction of `Spec R^sigma`, finiteness, and a non-isomorphism proof do not alone establish its claimed canonical Shimura interpretation. The follow-up did not locate a canonical-model/reciprocity comparison for this adjoint object in the inspected corresponding modules. That is an unestablished bridge, not a proof that the scheme itself is wrong.
6. **No completion inference from donor checks:** absence of `sorry` or a small axiom set would validate proofs of the stated propositions, not prove that those propositions equal Vasiu's claims.

## 10. Mathematics to Preserve

The supplied audit identified useful work that the follow-up does not invalidate wholesale:

- represented modular group/lattice constructions and separate exact reductivity work;
- finite-adelic topology, local compactness, total disconnectedness, and congruence neighbourhood infrastructure;
- finite-group quotients and quotient-in-stages results;
- component comparison over the correct K0 and normal-flat clopen extension results;
- corrected compact-level and Remark 3.2.15 calculations;
- represented tower, cofinality, and inverse-limit machinery;
- explicit cover/quotient non-isomorphism results, subject to the arithmetic identification qualification above;
- full-object non-smoothness results under their stated nondiscrete-action hypotheses;
- crystalline/Dieudonne candidate-versus-source quarantines;
- newer AE.3 closure work that refuses unsupported torsion-free-to-flat or ideal-to-Hopf upgrades.

Preservation means retain the local mathematics and its hypotheses. It does not certify that every existing production use has the intended source meaning.

## 11. Consolidated Repair Order

Keep the project's milestone names, but distinguish banked local results from source-faithful milestone closure. Most live repairs concern final assembly; earlier mathematical components need targeted semantic revalidation where their indices change.

### R1. Freeze the source objects and the target proposition

State which theorem is the full-object Target M and which are finite-level or modular nonvacuity intermediates. Specify the actual full generic object, p-adic level, continuous away-from-p action, equivariant identification, and genuine healthy-regular test notion. Reconcile the output proposition, not only the input carrier.

Exit: there is no silent substitution of a fixed finite-level scheme for the full generic object and no claim that a partial predicate is the complete source definition.

### R2. Repair level and morphism semantics

Make the production interpretation depend on the required levels and actual maps, or restrict the interface explicitly to the fixed diagram whose interpretation is proved. Separate the good base from level three. Formalize pro-etale EP invariance only with justified test-class hypotheses; derive the appropriate exclusion regression and good-level EP consequences.

Exit: the old K(3) choice cannot silently certify the good region, and finite-member EP is not an unjustified residual assumption.

### R3. Construct the normalization-first source objects

Construct the actual ambient moduli object and actual full Hodge generic morphism. Define the normalization from them. Prove the precise lifting, regularity/formal-smoothness/healthiness, EP, and action-extension results at those objects. Derive the finite quotient/tower certificates, using the banked infrastructure where appropriate.

Exit: `NormalizationLiftsHealthyRegular` and analogous source obligations are supplied by proofs, not new caller fields; the resulting theorems are consumed by production.

### R4. Remove conclusion-bearing production inputs

Replace the live cover presentation with the constructed model and derive normalization, pro-etaleness, and ICM properties. Replace whole-cover connectedness by source component selection and descent. Remove duplicate assumptions from the transfer carrier only after the corresponding proofs exist.

Exit: signature inspection shows the relevant assumption has disappeared rather than moved into another aggregate.

### R5. Reconcile state and quarantine legacy endpoints

Establish one current authoritative checkpoint with explicit historical sections. Quarantine wrong-base AE.3 and legacy reductivity APIs without unrelated mathematical rewrites. Reconcile milestone claims with the corrected conclusion and object contracts.

Exit: future continuation cannot select incompatible mathematical frontiers from different authoritative files.

### Verification policy for a later repair

Use focused proof development and checks. A later stable milestone may warrant broader regression verification, subject to the user's build constraints. This report does not request or install a global audit subsystem, and it does not authorize an immediate full build.

## 12. Bottom Line

**The largest remaining risk is proving increasingly sophisticated theorems about a progressively altered substitute for Vasiu's objects.**

The correct response is not to discard the mathematical library, nor to count more filled fields. It is to fix the source contract, repair the actual object/level/action/test-class interpretation, and then reuse the banked proofs at those honest indices.

Until that is done, the current source supports conditional assembly and valuable auxiliary mathematics, but not a source-faithful completion claim for Target M.

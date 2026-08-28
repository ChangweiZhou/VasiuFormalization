> **HISTORICAL REPORT.** This file is not authoritative after Revision 5.0.
> See the repository-root `PROJECT_STATUS.md`, `CURRENT_FRONTIER.md`, and
> `docs/reports/HOSTILE_AUDIT_RECONCILIATION_REV5.md`. Generated semantic-gate
> counts below are historical; the global audit/report subsystem is retired.

# Project status — historical rollback document

This file supersedes the status language of every older report in this
repository.  Where an older document says a Moonen claim is "proved",
"resolved", "closed" or "final", read it as **blueprint** unless this file says
otherwise.  Older documents are kept for their technical content and their
record of what was attempted; their headline verdicts are withdrawn.

## The three closure targets

Nothing here may be called "complete" without naming the target.

| target | meaning | state |
| --- | --- | --- |
| **H — hygiene** | no hidden semantic-vacuity pattern in public endpoints; no unexplained bare `Prop` fields; no discarded load-bearing computations; no conclusion-equivalent interfaces; every projection-only and `rfl` proof reviewed and classified | **closed as a repository-hygiene target**: 0 unsuppressed errors, 0 unsuppressed warnings; residual findings are informational and carry machine-readable reasons (see below) |
| **O — honesty** | theorem names match their formal scope; every endpoint classified; source records attached; scope restrictions in types; build and axiom claims reproducible | machine-enforced; source fidelity limited by the missing primary text (below); every semantic signature is now classified field-by-field for source-type fidelity in `GLOBAL_SOURCE_TYPE_CENSUS.md`, and several are under-typed |
| **M — mathematics** | actual Shimura data, algebraic groups/group schemes, reflex fields, integral models and integral canonical models instantiate the abstract signatures, and the Moonen-facing endpoints are applied to those objects | **open** |

**Target M is open.**  No endpoint in this repository is a theorem about actual
Shimura varieties, and this repository does not prove Vasiu's integral
canonical model theorem.

### Definition of Target-H closure

Target H may be marked **closed** only if the panic-free generated report has

```text
0 errors
0 warnings
```

Informational findings are allowed, provided each one is a classified/disclosed
item with a machine-readable reason (a registry justification such as
`moonenv_semantic_field_justification`, or a `moonenv_discarded_ok` payload that
the gate prints under `suppressed authored-discarded finding:`).  A finding may
never be silenced without its reason travelling with it.

"H closed" is **not** the same as "all mathematics proved".  H is a
repository-hygiene target only.  The authoritative reading is:

```text
H — closed as a repository-hygiene target:
0 unsuppressed errors, 0 unsuppressed warnings.
Remaining semantic assumptions are Target O/M items and are disclosed as
informational findings.
```

The live figure is the one produced by the current, panic-free gate runner and
recorded in the generated `AUDIT/gate_report.md`:

```text
0 errors
0 warnings
113 informational findings
```

**These counts are semantic-gate counts only.**  `semantic gates: 0 warnings;`
the full Lean build still emits ordinary linter/deprecation warnings that are
outside Target H.  `AUDIT/build.log` does contain such Lake/Lean warnings
(unused variables, deprecations, and the one intentional failing fixture the
gate machinery requires); `0 semantic-gate warnings` does **not** mean
`0 Lake/Lean linter warnings`.  Ordinary linter warnings are tracked separately
and do not change Target H unless a semantic gate explicitly promotes them.

The three residual G5a entries are among those informational findings: they were
individually adjudicated as nondefects (two elaborator false positives on a
binder genuinely consumed by `▸`, and one load-bearing shadowed hypothesis whose
deletion was tried and broke the proof) and are registered
`@[moonenv_discarded_ok "…"]` in
`RequestProject/Audit/DiscardedSuppressions.lean`, so the report prints the
reason next to each one.  No mathematical proof was edited in order to satisfy
the gate.  See `HYGIENE_TARGET_H_CLOSURE.md`.

The G5a count is a number of *deduplicated authored-binder classes* — a
conservative proxy for source sites, not an exact source-site count; see
`SEMANTIC_GATE_SELF_AUDIT_1.md` and the G5a section of
`SEMANTIC_GATE_SPECIFICATION.md`.

### Historical sequence of G5a counts

The figures below are **not** competing measurements of one quantity: the
detector and the deduplication key changed, and two of the runs predate the
panic fix of `SEMANTIC_GATE_PANIC_AUDIT.md`.  Only the last line is live.

```text
45  = pre-self-audit historical count;
59  = immediate post-self-audit count;
60  = later pre-panic-fix count;
70  = first authoritative panic-free G5a baseline;
41  = post-burn-down-2 panic-free count;
 3  = post-burn-down-3 panic-free count.
```

The live count is **3**, all three suppressed with reasons and therefore
informational rather than warnings; see `DISCARDED_EVIDENCE_BURNDOWN_3.md` and
`HYGIENE_TARGET_H_CLOSURE.md`.  The `41`
checkpoint is frozen in `PANIC_FREE_GATE_BASELINE_41.md`, the round-2 details in
`DISCARDED_EVIDENCE_BURNDOWN_2.md`, and the detector history in
`SEMANTIC_GATE_SELF_AUDIT_1.md` §3.  Older reports keep their own dated figures
and are not rewritten.

The three residual classes are *not* closable by deletion: two are elaborator
artefacts of a genuine use, and one is a load-bearing shadowed hypothesis whose
removal was attempted and reverted.

## Current status wording (authoritative)

```text
The Moonen layer remains a compiled blueprint.
The trivial model demonstrates semantic trivializability of the abstract layer.
The toy model demonstrates only that the framework can express nontrivial
predicates.
No intended Shimura-theoretic semantic instance has been constructed.
```

## Classification of the public surface

Every classification is a Lean attribute, checked by Gate G0 and reproduced in
`AUDIT/gate_report.md`.

### Blueprint endpoints

A *blueprint endpoint* specifies what must be supplied in order to prove the
corresponding claim.  It is quantified over abstract semantic signatures whose
meaning the caller chooses, so it is **not** a theorem about Shimura varieties.

| endpoint | source label |
| --- | --- |
| `VasiuICM.goodHodgeCover_classicalAdjoint` | Moonen §5, Claim 5.9.5 |
| `VasiuICM.goodHodgeCover_simpleFactors_to_product` | Vasiu math/0307098 §6.5.1 |
| `VasiuICM.moonen_claim_5_9_2_from_actual_corrected_source` | Moonen §5, Claim 5.9.2 |
| `VasiuICM.vasiu_corrected_AE3_reductive_closure` | Vasiu corrected AE.3 corpus |
| `VasiuICM.DerivedCentreGeometry.vasiu_lemma_3_1_6` | Vasiu Lemma 3.1.6 (Moonen Problem 5.9.4) |
| `VasiuICM.preabelian_integralCanonicalModel_corrected_p_ge_5` | Moonen §5, residual passage before 5.9.6 |
| `VasiuICM.preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5` | as above, one simple classical factor |
| `VasiuICM.preabelian_integralCanonicalModel_from_goodCover_p_ge_5` | as above, from a supplied good cover |

Each of these now carries a **compiled trivial-model certificate** (Gate G1):
an explicit interpretation of its semantic signatures in which every geometric
word means `True`, together with the reduction of its conclusion.  See
`RequestProject/Audit/TrivialMoonenModel.lean` and
`RequestProject/Audit/TrivialAE3Model.lean`.  Gate G1 makes those certificates
a hard bar: an endpoint with a trivial model may not be classified stronger
than blueprint.

### Verified endpoints

Verified mathematics about concrete Mathlib-grounded objects, with no
uninstantiated semantic signature:

* `VasiuICM.Verified.kummerAlgebra_isEtale_of_exponent_zero`;
* `VasiuICM.truncatedExp_smul_mul_truncatedExp_smul`.

The wider verified algebraic core (`RequestProject/Verified/`) is substantial
and `sorry`-free, but it is *local algebra*, not Shimura theory.

## Findings that changed the mathematics

* **`SimpleClassicalGoodCoverTheoremInterfaces` was uninhabited.**  The
  universally quantified leaf-interface package demanded perfectness of the
  alternating form of *every* source package, including degenerate ones.  It is
  quarantined; the live interface is the per-leaf
  `SimpleClassicalLeafTheorems`.  The emptiness is proved in
  `RequestProject/Audit/TrivialMoonenModel.lean`
  (`simpleClassicalInterfaces_isEmpty`).
* **The top-level case split in Claim 5.9.2 was decorative.**  It has been
  removed; the erasure and dependency comparison are recorded in
  `RequestProject/Audit/Claim592Erasure.lean` and `AUDIT/claim592_erasure.md`.
  The case evidence remains load-bearing one level down, inside the statement.
* **`AE3CorrectedOverlapEvidence` no longer carries caller-chosen
  propositions.**  Its four bare `Prop` fields with their own witnesses were
  replaced by actual equalities of actual overlap objects
  (`AE3OverlapObjects.Identified`).
* **The strict-henselization and generic-reductivity fields of
  `VasiuAE3ActualSourceData` were caller-selected predicates.**  Strict
  henselization is now spelled with Mathlib's `HenselianLocalRing`,
  `IsLocalHom` and `IsSepClosed`; generic reductivity is an explicitly named
  external hypothesis indexed by the actual generic group.
* **The affine descent layer lost its bare `Prop` descent fields.**  Local and
  descended affine groups now carry actual `Group` structures and the local
  pullbacks are actual `MonoidHom`s.

## Nontrivial toy model, and the quarantine of its proxy semantics

`RequestProject/Audit/NontrivialToyModel.lean` is the Phase 1 milestone: one
interpretation of the good-cover vocabulary in which the semantic predicates
are actual conditions on actual Mathlib objects, each with a positive **and** a
negative witness, plus an explicit nontriviality witness (`5Z` is not good at
`5` but is good at `3`).  It is labelled

```text
TOY MODEL — NOT A SHIMURA-THEORETIC INSTANTIATION.
```

and Gate G0 forbids a toy instance from also being a public endpoint, so it
cannot upgrade any classification.

The proxy definitions it interprets by live in
`RequestProject/Concrete/ToyGroupLatticeSemantics.lean`, prefixed `Toy`, with a
module-level warning:

```text
These are provisional proxy semantics for the toy-model audit only.
They are not asserted to be Vasiu's exact Shimura-theoretic definitions.
```

`RequestProject/Conditional/HodgeCoverTheory.lean` deliberately does **not**
import that file.  Most of its semantic vocabulary is still caller-selected, and
moving a notion out of the signature is only legitimate after a source-fidelity
audit of that notion; that is done one cluster at a time.  Three clusters have
been carried out so far — perfect alternating forms (cluster 1), the §5.8.3
good-lattice context (cluster 2), and the reflex-field codomain and compositum
(cluster 3) — and the corresponding concrete modules
(`RequestProject/Concrete/AlternatingPairing.lean`,
`PerfectAlternating.lean`, `GoodLattice.lean`, `ReflexNumberField.lean`) are the
only concrete mathematics the blueprint layer imports.  Everything else in the
signature remains caller-selected; see
`ARCHITECTURE_INVERSION_CLUSTER_4_SELECTION.md` for the audit of what is still
typed too weakly.

## Trivial-model certificate

`RequestProject/Audit/TrivialMoonenModel.lean` compiles the all-`PUnit`/
all-`True` interpretation, applies the *existing public* preabelian endpoint to
it (`Moonenv.TrivialModel.trivial_preabelian_endpoint`), and proves that under
this interpretation the endpoint's conclusion is definitionally

```text
5 ≤ 5 ∧ True ∧ True ∧ True ∧ True
```

(`Moonenv.TrivialModel.trivial_preabelian_endpoint_conclusion`).  The canonical
handles are `trivialHodgeCoverTheory`, `trivialGoodHodgeCover`,
`trivialPreabelianSourceData` and `trivial_preabelian_endpoint`.
`RequestProject/Audit/TrivialAE3Model.lean` does the same for the corrected
AE.3 / Claim 5.9.2 signatures over a genuine strictly henselian base.

## Claim 5.9.2 evidence-erasure audit

`RequestProject/Audit/Claim592Erasure.lean` proves that the explicit top-level
three-way case split of `VasiuICM.moonen_claim_5_9_2_corrected` is removable:
`claim592_erased` proves the same statement for the same data with no case
analysis, and `claim592_erasure_agrees` records that the statements coincide.

This is **not** the claim that every AE.3 input is unused.  The case evidence
remains load-bearing one level down and inside the *statement*:
`AE3CorrectedReductiveClosure D C` is defined in terms of the generic
compatibility field `AE3CorrectedOverlapEvidence.compatible`, and
`claim592_load_bearing_field` exhibits exactly that field being used.  The
generated `AUDIT/claim592_erasure.md` lists the constants of each proof.

## Architecture inversion, cluster 1: perfect alternating forms

`SEMANTIC_DEFINITION_SOURCE_FIDELITY.md` audits thirteen semantic notions of
the abstract signature against Vasiu's text.  Exactly one of them,
`IsPerfectAlternating`, came out as `EXACT_MATCH`: Vasiu §2.1 calls a bilinear
form on `M` *perfect* when it induces an isomorphism of `M` onto its dual, and
a perfect alternating form makes `(M, ψ)` a symplectic space.

That one notion — and only that one — has been moved out of the caller-selected
signature:

* `RequestProject/Concrete/PerfectAlternating.lean` defines
  `VasiuICM.IsPerfectAlternating` globally over an arbitrary `CommRing`, with a
  positive witness (`standardSymplectic_isPerfectAlternating`), a negative
  witness (`doubledSymplectic_not_isPerfectAlternating`) and the stability
  theorem `IsPerfectAlternating.directSum` that the blueprint product needs;
* the field `IsPerfectAlternating` has been **removed** from
  `VasiuICM.HodgeCoverTheory`, and `GoodHodgeCoverData` now carries an actual
  form together with the single hypothesis
  `alternatingForm_perfectAlternating : IsPerfectAlternating alternatingForm`;
* `RequestProject/Audit/GateTests.lean` carries a regression guard that fails
  the suite if a caller-selected `IsPerfectAlternating` field is reintroduced.

Dependency direction is `Mathlib → Concrete → Conditional adapter → blueprint`.
No unrelated semantic field was migrated;
`ARCHITECTURE_INVERSION_CLUSTER_1_REPORT.md` records the exact list of fields
that remain caller-selected.

## Architecture inversion, cluster 3: reflex fields and their compositum

Vasiu §2.6 places the reflex field `E(G,X)` inside a **fixed** algebraic closure
of `ℚ`, and §6.5.1.1(c) composes two such fields by the field compositum.  The
former signature let the caller pick both the ambient type and the composition
law (the toy model used `ℕ` with `Nat.lcm`).  The fields

```lean
ReflexFieldObject : Type u
ReflexComposite   : ReflexFieldObject → ReflexFieldObject → ReflexFieldObject
```

are gone.  Reflex fields are now `VasiuICM.ReflexNumberField`
(`RequestProject/Concrete/ReflexNumberField.lean`): an
`IntermediateField ℚ (AlgebraicClosure ℚ)` together with a `FiniteDimensional ℚ`
proof.  The compositum is `ReflexNumberField.composite`, the lattice join `⊔`,
with `composite_comm`, `composite_assoc`, `composite_idem`,
`le_composite_left`, `le_composite_right` and a `finrank` bound as theorems, and
the containments `E(G,X) ≤ E(cover)`, `E(toric) ≤ E(cover)` are now theorems
rather than external fields.

The two *values* `ReflexField` and `ToricReflexField` remain **external**:
`E(G,X)` cannot be computed before `X` and `μ_X` are formalized.  The cluster is
therefore classified by a split verdict — codomain and compositum exact, values
`SOURCE_TYPED_BLUEPRINT` — in `SEMANTIC_DEFINITION_SOURCE_FIDELITY.md`.  Details
in `ARCHITECTURE_INVERSION_CLUSTER_3_REPORT.md`; a regression guard in
`RequestProject/Audit/GateTests.lean` fails the build if the two removed fields
reappear in the source-facing signature.

## Discarded-evidence burn-down, round 1 (historical: superseded runner)

*The counts in this section are the round-1 figures, produced by the G5a
detector as it stood before the deduplication-key repair of
`SEMANTIC_GATE_SELF_AUDIT_1.md` §2.5 and before the panic fix of
`SEMANTIC_GATE_PANIC_AUDIT.md`.  They are retained as a record of that round
and are **not** the live count, which is 3.*

The syntactic Gate G5 reports 32 896 findings when run unfiltered over the whole
repository, of which over 97% are elaborator artefacts.  Gate **G5a**
(`authoredDiscardedEvidence`) is the precise replacement: it keeps only
user-named, proof-typed discarded bindings, deduplicated per source site, and
is scoped to every project module.  On that measurement the repository started
at **63** evidence-erasure sites; removing the unused `set … with h` naming
equations (18 lines across six files, no mathematics touched) closed **18** with
none introduced, leaving **45**.  Details in
`DISCARDED_EVIDENCE_BURNDOWN_1.md`.

## Discarded-evidence burn-down, round 2 (historical)

Round 2 is the first burn-down measured by a **panic-free** runner.  Its
baseline is therefore `70`, not `45`/`59`/`60`.  Three decorative sites and one
coherent 27-class family were treated, 13 further classes were classified as
detector duplication rather than deleted, and the run ended at

```text
0 violations, 41 warnings, 112 informational
```

with no new warnings.  Details in `DISCARDED_EVIDENCE_BURNDOWN_2.md`; the
frozen baseline is recorded in `PANIC_FREE_GATE_BASELINE_41.md`.

## Discarded-evidence burn-down, round 3 (current)

Round 3 re-measured the baseline after cluster 3 (again `41`), treated nineteen
files across several small genuine clusters — the `ChevalleyRootHomomorphismFormulaData`,
`polynomialAtEnd_commute_of_commute` and `truncatedExp_*` families first — and
ended at

```text
0 violations, 3 warnings, 112 informational
```

Net closure 38, with four cascade warnings introduced and closed in the same
round, two classes recorded as gate false positives and one as load-bearing.
Details in `DISCARDED_EVIDENCE_BURNDOWN_3.md`.

The figures in this section are the dated round-3 record and are not rewritten.
*After* round 3 the three residual classes were registered
`@[moonenv_discarded_ok "…"]` with declaration-specific reasons, which moves them
from warning to informational severity — with the reason printed — without any
change to the mathematics.  The live report is therefore
`0 violations, 0 warnings, 113 informational`; see
`HYGIENE_TARGET_H_CLOSURE.md`.

## Concrete affine-group layer — implementation checkpoint

The following records the state of the concrete (non-blueprint) affine-group
layer, superseding earlier descriptions of these items as future work:

```text
Q-affine-group Hopf carrier foundation: IMPLEMENTED
functor of points:                      IMPLEMENTED
AE.3 Hopf representability pilot:       IMPLEMENTED
Hopf ideals / quotient Hopf algebras:   IMPLEMENTED
closed subgroups / kernels:             IMPLEMENTED
affine-group base change / generic fibre: IMPLEMENTED
generic-fibre extension-contraction:    IMPLEMENTED
AE.3 local affine representability:     MIGRATED
AE.3 descended affine representability: MIGRATED
AE.3 source-package local groups:       MIGRATED
AE.3 schematic closure:                 STILL UNDER-TYPED / OPEN
flat schematic closure:                 OPEN (coideal descent, flatness,
                                              fibre reductivity)
```

* `RequestProject/Concrete/AffineGroupHopf.lean` — `AffineGroupHopf R`, a
  finite-type commutative Hopf-algebra carrier.
* `RequestProject/Concrete/AffineGroupPoints.lean` — the functor of points
  `G.Points A` with its group structure.
* `RequestProject/Concrete/HopfIdeal.lean` — Hopf ideals with all three
  conditions, and quotient Hopf algebras *proved* rather than assumed.
* `RequestProject/Concrete/AffineClosedSubgroup.lean` — closed subgroups as
  Hopf ideals, injectivity of the inclusion on all algebra-valued points,
  kernels of morphisms with their pointwise characterisation, and `μₙ`
  (source-facing index `n : ℕ+`; the integer-indexed Laurent construction is
  the low-level `muPowerIdeal` / `muPowerSubgroup`).
* `RequestProject/Concrete/AffineGroupBaseChange.lean` — base change of affine
  groups, morphisms, Hopf ideals and closed subgroups along `R → S`; the point
  universal property `(G.baseChange S).Points B ≃* G.Points B`; and the generic
  fibre `G.genericFibre K = G ×_R K`, which is a *construction*, not a datum.
* `RequestProject/Concrete/GenericFibreLocalization.lean` — `K ⊗[R] A` as a
  localization of the `R`-module `A` at the nonzero divisors, with
  extension–contraction (`map_comap_eq`), saturation
  (`comap_map_eq_of_saturated`) and flat ⇒ saturated
  (`saturated_of_flat_quotient`).
* `RequestProject/Conditional/AE3AffineGroupHopfPilot.lean` — the AE.3 Hopf
  representability pilot, with bialgebra equivalences on overlaps and explicit
  nonempty indexing.

**Public AE.3 migration performed.**  `LocalAffineGroupDescentData` and
`AffineGroupDescentEffectivity` no longer carry detached abstract `Group`
carriers: the local objects are now actual `AffineGroupHopf D.R` values with
algebra equivalences onto the diagram's local coordinate algebras, and the
descended object is an actual `AffineGroupHopf D.R` whose coordinate algebra is
equivalent to the diagram's global equalizer subalgebra, together with genuine
`AffineGroupHopf.Hom` pullbacks and their coordinate compatibility.  The
source-side package `VasiuAE3ActualSourceData` likewise now carries actual
local affine groups.  See `PUBLIC_AE3_LOCAL_GROUP_MIGRATION_REPORT.md`,
`PUBLIC_AE3_DESCENDED_GROUP_MIGRATION_REPORT.md` and
`PUBLIC_AE3_ADAPTER_MIGRATION_REPORT.md`.

**Public AE.3 schematic-closure migration performed.**  The bare
`SchematicClosure : Set AmbientGL` and its two caller-supplied inclusions are
gone from `AmalgamatedEmbeddingClosureData` and from the source package.  The
ambient object is an actual `AffineGroupHopf`, the amalgamated group an actual
closed subgroup given by a `HopfIdeal`, the generic fibre the constructed base
change, and the schematic closure the contracted ideal; the equality of the two
is the theorem `amalgamatedGroup_eq_schematicClosure`.  The identification of
the closed subgroup with the descended affine group is a **bialgebra**
equivalence (`descendedCoordEquiv : … ≃ₐc[D.R] …`), so it identifies affine
groups and not merely affine schemes.

**What that migration does not claim.**  The package still *supplies* the hard
geometric inputs: `descendedIdeal` (an actual Hopf closed-subgroup realization
of the descended group), `descendedFlat` (its flatness over the base) and
`genericFibre_eq_original` (the prescribed generic-fibre identity).  Relative to
those inputs the equality with the schematic closure is a theorem by
extension–contraction and saturation — it is **not** a first-principles proof of
flat closure.  Coideal descent is not proved from contraction alone either; it
is supplied through the actual descended Hopf ideal and transported across the
proved closure equality.  The flat schematic closure as source mathematics
(`AE3_FLAT_SCHEMATIC_CLOSURE_TARGET.md`) therefore remains open, and the
retracted "torsion-free ⇒ flat" step stays retracted (see
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md`).  Details:
`PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`.

**Scope correction: radicality is not reductivity.**  The source-package field
formerly called `genericReductivity : GenericReductivityHypothesis …` is now
`genericIdealRadicality : GenericIdealRadicalityHypothesis …`.  Its only formal
content is that the generic-fibre Hopf ideal is radical — the last link of
`reductive ⇒ smooth ⇒ reduced ⇒ radical` — and it is consumed by
`genericFibreSubgroup_isReduced`.  Actual reductivity remains external
Target-O/M mathematics.

**Residual under-typing (not repaired in this round).**  `AE3ActualPairwiseOverlap`
(overlap groups as `Set`s of bare types), `AUTss` (a bare type with a chosen
`Group` structure and a bare function action), `DerivedCentreGeometry`,
`HodgeCoverTheory` and `CorrectedPreabelianSourceData` remain under-typed; the
priority order for the next clusters is `POST_PUBLIC_AE3_HOSTILE_AUDIT.md`.

**Closure target retyped.**  `RequestProject/Open/FlatSchematicClosureTarget.lean`
no longer supplies the generic fibre: the datum is now just
`R, K, ambient : AffineGroupHopf R, genericIdeal : HopfIdeal K O(G_K)` with
`O(G_K)` the actual base change.  Four of the seven former target fields
(`closure_counit_stable`, `closure_antipode_stable`, `closure_generic_fibre`,
`closure_minimal`) are now theorems, and fibre reductivity is a predicate of an
actual `AffineGroupHopf (R ⧸ m)`.  The genuinely open content is
`closure_comul_stable`, `closure_flat`, `closure_fibre_reductive`; see
`FLAT_SCHEMATIC_CLOSURE_TARGET_RETYPE_REPORT.md`.

## Correction, 2026-08-10 — component and overlap bases of corrected AE.3

The previous statement "the overlap base is `D.R`"
(`AE3_PAIRWISE_OVERLAP_GROUP_BASE_AUDIT.md` §1, now marked superseded)
described the old formal package, not Vasiu's source.  Source fidelity requires
quotient component bases `R/I_i` and pairwise overlap bases `R/(I_i+I_j)`.

Vasiu §4.3.6(3) works with ideals `I_i ⊂ R`, each an intersection of
codimension-zero primes and with `⋂ I_i = 0`; the local reductive closures
`H'_i` live over `R/I_i`; for two components he sets `R_12 := R/(I_1+I_2)`,
proves the two pullbacks agree first over `Spec(R_12)_red` and then over all of
`R_12` (via `N := nilradical(R_12)`, `N^n = 0`), and glues along that common
group.  The fact that every algebra and group of the formal package is over
`D.R` is therefore **not** evidence that `D.R` is the source base; it is
evidence that the quotient-base geometry has not yet been encoded.

Accordingly, `quotientIdeal`, the local/overlap/triple coordinate algebras,
`LocalReductiveClosureGroup`, `AE3ActualPairwiseOverlap.ambientGroup` and the
global `nilradical` are reclassified from `TYPE_EXACT` to the new census status
`STRUCTURALLY_REAL_BUT_WRONG_BASE`.  The `Set → ClosedSubgroup` migration of the
two overlap groups is **not** retracted and must not be reverted; only its base
ring is wrong.  A separate open source-reading question is recorded: the source
sentence about pullbacks to `Spec(R/(I_i ∩ I_j))` is direction-of-arrows
problematic for an ordinary base change from `R/I_i` and is flagged, not
repaired.

See `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`.  This is an audit and
status retraction only; no Lean object was rebased in the round that recorded
it.

## Source-type fidelity

Every registered semantic signature has been classified field-by-field in
`GLOBAL_SOURCE_TYPE_CENSUS.md`, and the governing status of each is emitted
machine-readably into the generated report by
`@[moonenv_source_type_status …]` (`RequestProject/Audit/SourceTypeCensus.lean`).
A G3 justification means "known and disclosed", never "source-type faithful".

The first item of the census priority table has been repaired: the
Weil-restriction source field of
`VasiuICM.GoodHodgeCoverWeilRestrictionSource` is now an actual totally real
number field unramified at `p` (`VasiuICM.TotallyRealUnramifiedField`), so the
signature moves `DETACHED_SEMANTIC_PREDICATE → SOURCE_INDEXED_BUT_UNDER_TYPED`;
see `ARCHITECTURE_INVERSION_CHEAP_CLUSTER_REPORT.md`.  This repair removed two
G3 detached-predicate findings, which is why the live informational count is
`113` rather than the `115` recorded when Target H was closed: the drop is a
fidelity improvement, not a loss of gate coverage (the gate catalogue and the
regression suite are unchanged).

The ℚ-algebraic-group carrier selected in
`Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md` is no longer a blocked item: the
Hopf carrier, its functor of points, Hopf ideals, quotients, closed subgroups
and kernels are implemented (see the checkpoint above), and the public AE.3
local/descended group signatures have been migrated onto that carrier.  What
remains for the census priority table is the schematic-closure part of the AE.3
signatures, the flat schematic-closure layer itself, and the remaining
algebraic-group and scheme-level typing tracks.

## Source fidelity

Moonen's §5 primary text is **not** available in this repository.  No endpoint
is classified `verbatim`; the Moonen-labelled ones are recorded as
`primary text unavailable`, and the Vasiu-labelled ones as
`checked paraphrase`.  See Gate G9 and `SOURCE_LEDGER.md`.  Corrected Vasiu
statements are distinguished from the original publications in the endpoint
names and docstrings.

### Correction, 2026-08-12 — Vasiu's primary text *is* available

The archive `arXiv-math0307098v1.gz` (Vasiu, *Integral canonical models of
Shimura varieties of preabelian type*) is in this repository and has been
decompressed to `Va3_src/Va3_2003.tex`.  §4.3.4–§4.3.7 can therefore be quoted,
and `AE3_R0_R_GENERIC_ROLE_AUDIT.md` §1 does so.  Two consequences:

* the corrected-AE.3 statements of §4.3.6(3) and §4.3.7(3) are
  **`SOURCE_EXACT`**, superseding the `CHECKED_PARAPHRASE` status asserted in
  `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md` §1.1;
* the *Moonen* side is unaffected: Moonen's §5 text remains unavailable.

### New open defect: the `R₀` / `R` / `K` source-role conflation

Quoted §4.3.6(3) makes the descent base `R` **noetherian, reduced, faithfully
flat, local** over a discrete valuation ring `O`, and the strict henselization
of a **noetherian integral local subalgebra `R₀ ⊆ R`**; it then equips `R` with
ideals `I_i` that are intersections of codimension-zero primes with
`⋂ I_i = 0`.  The public corrected-AE.3 package instead asserts `IsDomain R`
and `IsFractionRing R K`, i.e. it puts the integral generic-fibre role of `R₀`
and the reducible descent role of `R` on one carrier.  This is recorded as
`SOURCE_ROLE_CONFLATION` in `GLOBAL_SOURCE_TYPE_CENSUS.md` §10.2, with the
selected repair route (Route A: the contraction machinery moves to
`R₀`/`Frac(R₀)`; component and overlap geometry stays over the reduced `R`) in
`AE3_R0_R_GENERIC_ROLE_AUDIT.md` §7.  Two further role errors are recorded
there: the source's "generic fibre" in §4.3.4–§4.3.6(3) is `π`-inversion, not a
fraction field, and the nilpotent thickening lives on `R₁₂ = R/(I₁+I₂)`, not on
`R`.  **Target O is unchanged: open.**

## Correction of a round-6C status claim (round M-CRYS 6D, locally free category)

The Messing universal-vector-extension layer previously stated that the exact
remaining classical input for

```text
AbelianSchemeUniversalVectorExtensionExists A
```

was `LocallyFreeVectorGroupsAreFree (Spec R)` together with the finite-**free**
`MazurMessingRepresentabilityTheorem A`.  That claim is **withdrawn**:
`LocallyFreeVectorGroupsAreFree` is false over a general base scheme, so it may
not appear in a final existence theorem.

The classification has been redone over the actual source category — finite
**locally free** vector groups, i.e. actual commutative group schemes carrying
`VasiuICM.IsVectorGroupLocally` — and the corrected, source-facing bridge is

```text
abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree :
  MazurMessingRepresentabilityTheoremLocallyFree A → AbelianSchemeUniversalVectorExtensionExists A
```

which mentions no global-freeness statement (guarded).  The finite free
development of round 6C is retained and is now a proved *specialization* of the
corrected one.  Details and the exact remaining boundaries are in
`LOCALLY_FREE_VECTOR_EXTENSION_CLASSIFICATION_REPORT.md`; the retraction is
recorded in `VECTOR_EXTENSION_REPRESENTABILITY_REPORT.md` §14.  **Target M is
unchanged: open.**

## The locally-free pushout is constructed (round M-CRYS 6E, contracted product)

The pushout-existence boundary of the locally-free classification,

```text
VectorExtensionPushoutRepresentabilityLocallyFree A
```

is no longer an assumption of that layer.  It is now derived from the
contracted product `E ×^K V`, built as the quotient of the actual prequotient
`E ×_S V` by the actual free antidiagonal `K`-action
`k · (e, v) = (e + i(k), v − φ(k))`:

```text
Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree
  (hQ : ContractedProductQuotients A) : VectorExtensionPushoutRepresentabilityLocallyFree A
```

in `RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean`.
Proved in that round, with no `sorry` and no new axiom: the descended
commutative group-scheme structure on the quotient, the projection to `A`, the
inclusion of `V`, the identification of the kernel of `E_φ → A` with `V`, the
canonical map `u : E → E_φ`, and the extension pushout universal property
`IsExtensionPushoutLF φ X (E ×^K V) u`.  The finite-free pushout statement is
obtained by specialization, not by a second construction.

**Exact remaining input, honestly stated**: the boundary is *reduced*, not
eliminated.  What remains is the effectivity statement
`ContractedProductQuotients A` — the prequotient admits an actual quotient
scheme by the free antidiagonal action, with the quotient map an affine
faithfully flat cover — together with the two general Stacks 02VL/02VM
fppf-local-on-source facts absent from the pinned Mathlib.  Neither mentions
the pushout; this is machine-checked by
`RequestProject/Audit/VectorExtensionContractedProductGuards.lean`.  See
`VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`.  **Target M is unchanged:
open.**

## Tame finite étale invariants are now a theorem

The named hypothesis `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` — the
"standard invariant theory" input of §7 of the source (Lemma `lem:free-quotient`,
Proposition `prop:downward-descent`) — has been removed from the repository.
`RequestProject/Verified/TameInvariantEtale.lean` proves

```text
VasiuICM.Verified.etale_fixedPoints_of_tame :
  [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
  [MulSemiringAction G B] [SMulCommClass G A B]
  [Module.Finite A B] [Algebra.Etale A B] ->
  IsUnit (Fintype.card G : A) -> Algebra.Etale A (FixedPoints.subalgebra A B G)
```

over an **arbitrary** commutative base ring, and
`RequestProject/Verified/TameFiniteEtaleInvariantUnconditional.lean` discharges the package
as `VasiuICM.Verified.tameFiniteEtaleInvariantPackage`.  The proof combines the Reynolds
retraction (flatness, module-finiteness and finite presentation of `B^G`), compatibility of
invariants with arbitrary base change (whence every field fibre of `B^G` is étale), and a
fibrewise criterion for formal unramifiedness proved here
(`VasiuICM.Verified.formallyUnramified_of_residueField_fibres`).

The source-derived completed local theorem therefore exists without its `Ftame` argument
as `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree`.

**Exact remaining inputs, honestly stated**: `CompletedLocalSmoothnessCriterionPackage`
(smoothness of the original essentially finite-type local algebra from a power-series
completion) is untouched, as are the crystalline-side gaps recorded in
`MATHLIB_GAPS.md`.  Machine-checked by
`RequestProject/Audit/TameInvariantEtaleGuards.lean`; report
`TAME_INVARIANT_ETALE_REPORT.md`.  **Target M is unchanged: open.**

## Two isolated standard inputs are now theorems (complete-local surjectivity; localized invariants)

Two named hypotheses have been removed from the repository.

**1. Cohen/Nakayama complete-local surjectivity** (equation (6.4) of Proposition
`prop:completed-local`).  `RequestProject/Verified/CompleteLocalNakayamaSurjectivity.lean`
proves

```text
VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent :
  [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S] (f : R ->+* S) [IsLocalHom f] ->
  IsAdicComplete (maximalIdeal R) R -> IsHausdorff (maximalIdeal S) S ->
  Function.Surjective (ResidueField.map f) ->
  (forall y in maximalIdeal S, exists x in maximalIdeal R, f x - y in (maximalIdeal S)^2) ->
  Function.Surjective f
```

and hence `VasiuICM.completeLocalTangentSurjectivityPackage`.  The completed-local
wrappers of `RequestProject/Bridge.lean` therefore exist without their `Cohen` argument in
`RequestProject/Verified/CompletedLocalEquivUnconditional.lean`.

**2. Localization commutes with invariants.**
`RequestProject/Verified/LocalizedTameInvariantUnconditional.lean` proves
`VasiuICM.Verified.isInvariant_localizedAdjacentAction` — for a finite group acting on `B`
by `A`-algebra automorphisms with `A = B^G`, the induced action on `B_{f(s)}` has
invariant subring `A_s` — with **no** domain or non-zero-divisor hypothesis, and hence
`VasiuICM.Verified.localizationTameInvariantPackage`.  The source-derived completed local
theorem therefore exists without its `Linv` argument as
`VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_unconditional`.

**Exact remaining inputs, honestly stated**: `CompletedLocalSmoothnessCriterionPackage`
(smoothness of the original essentially finite-type local algebra from a power-series
completion) and `TameFiniteEtaleInvariantPackage` (the fixed algebra of a tame finite
action on a finite etale algebra is etale) are untouched, as are the crystalline-side gaps
recorded in `MATHLIB_GAPS.md`.  (`TameFiniteEtaleInvariantPackage` was discharged in the
later round recorded above.)  Machine-checked by
`RequestProject/Audit/CompleteLocalNakayamaGuards.lean` and
`RequestProject/Audit/LocalizedTameInvariantGuards.lean`; report
`COMPLETE_LOCAL_AND_LOCALIZED_INVARIANCE_REPORT.md`.  **Target M is unchanged: open.**

## The pullback of a vector extension, and the descent datum (round M-CRYS 6P)

The fibre product `B ×_A E` of commutative group schemes is now **constructed**
(`VasiuICM.CommGroupSchemeOver.fibProd`: actual scheme-theoretic pullback,
group structure by representability of the functor of points), and with it the
pullback `f^*X` of a vector extension along a homomorphism `f : B → A` of the
base (`Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong` and its
locally-free-kernel version).  The pulled-back projection is an fppf cover *by
base change*, so no hypothesis is introduced.

Two consequences are unconditional:

```text
VectorExtensionByGroup.pullbackAlongProj_isSplit :
  Nonempty (X.pullbackAlong X.proj).Splitting
VectorExtensionByGroup.extClassLF_pullbackAlongProj :
  extClassLF (X.pullbackAlong X.proj) = extClassLF (trivialExtension X.E K)
```

— every vector extension is *trivial* after the fppf base change along its own
projection, the diagonal being a homomorphic splitting.  Hence
`contractedProductQuotient_pullbackAlongProj` supplies the contracted-product
quotient and its round-6E inputs after that base change, for every
`φ : K → V`, and `isoByLF_descentDatum` supplies the descent datum: the two
pullbacks of `proj^*X` to `E ×_A E` are isomorphic as extensions with kernel
`K`.

**Exact remaining input, honestly stated**: this round does *not* produce
`ContractedProductQuotients A`.  Items 2 and 3 of
`CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4 are now supplied; item 4 —
**effectivity** of the descent datum along the fppf cover `E → A` (Stacks 0246 /
02L5) — is not, and remains absent from the pinned Mathlib.  Machine-checked by
`RequestProject/Audit/VectorExtensionPullbackGuards.lean`; report
`PULLBACK_VECTOR_EXTENSION_REPORT.md`.  **Target M is unchanged: open.**

## `Γ(A, O_A) = K` over a field base (round M-CRYS 6M)

Over a **field** base the classical geometric input of round 6I is no longer a
hypothesis.  For an integral scheme `X` that is universally closed over `Spec K`
and carries a `K`-rational point, the structure morphism induces an isomorphism
on global sections:

```text
Scheme.isIso_appTop_of_universallyClosed_of_section :
  [IsIntegral X] → [UniversallyClosed f] → (e ≫ f = 𝟙) → IsIso f.appTop
```

`Γ(X, O_X)` is a field by Mathlib's `AlgebraicGeometry.isField_of_universallyClosed`;
the section splits the map on global sections, and a ring homomorphism out of a
field is injective, so the splitting is a two-sided inverse.  No algebraic
closedness and no finite-type hypothesis is used.  For a commutative group
scheme the required rational point is the identity section, whence over a field
base

```text
properConstancyIntoVectorGroups_of_universallyClosed
abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed
isUniversal_of_extVecRepresentationLocallyFree_of_universallyClosed
messingUniversalVectorExtensionExists_of_representability_over_field
AbelianSchemeCore.properConstancyIntoVectorGroups_over_field
AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field
abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field
structureSheafConstancy_of_universallyClosed
```

with **no** constancy or global-sections hypothesis; the last of these is the
general-base formulation `f_*O_A = O_S` of round 6I, which over `Spec K` (whose
only opens are `⊥` and `⊤`) is a theorem as well.

Modules `RequestProject/Crystalline/AbelianConstancyProperFieldBase.lean` and
`RequestProject/Audit/AbelianConstancyProperFieldBaseGuards.lean`; report
`ABELIAN_CONSTANCY_FIELD_BASE_REPORT.md`.  **Exact remaining inputs, honestly
stated**: integrality of the total space and universal closedness of the
structure morphism are explicit hypotheses (Mathlib cannot derive integrality
from smoothness plus geometric connectedness of the fibres); the base is a
field, so `f_*O_A = O_S` over a general base (`StructureSheafConstancy`) is
untouched; the representability boundary, the general non-split effectivity
input and Stacks 02VM are unaffected.  **Target M is unchanged: open.**

## The split locus needs no descent hypothesis (round M-CRYS 6L)

On the split locus the contracted-product construction no longer assumes either
fppf-local-on-source fact.  `ContractedProductQuotient.Inputs` was reduced to the
two properties of the descended projection that `MessingVectorExtension` actually
requires, and
`VectorExtensionByGroup.Splitting.projQ_eq` identifies that projection, for a
split extension, with the actual first projection `A x_S V -> A`, which is a base
change of `V -> S`.  Consequently `contractedProductQuotients_of_split`,
`vectorExtensionPushoutRepresentabilityLocallyFree_of_split` and
`vectorExtensionPushoutRepresentability_of_split` assume splitness alone, and
neither Stacks 02VL nor Stacks 02VM occurs in their dependency closures (guarded
by `RequestProject/Audit/SplitLocusUnconditionalGuards.lean`).  Stacks 02VM is
still unproved and is still needed for the general, non-split case, through
`ContractedProductQuotient.Inputs.of_lfpLocalOnSource`.  Splitness itself remains
a restriction, and Target M remains open.  Report:
`SPLIT_LOCUS_UNCONDITIONAL_REPORT.md`.

## Stacks 02VM: the geometry is proved, the algebra is isolated (round M-CRYS 6N)

`AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent`
proves the whole scheme-theoretic content of Stacks 02VM ("local finite
presentation is fppf local on the source") by affine charts: the image of an
affine chart of the cover is open, one shrinks to a basic open inside it, and the
resulting chart-level ring map is faithfully flat and of finite presentation.  The
only remaining input is the scheme-free statement of commutative algebra
`Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent` (descent of
finite presentation along a faithfully flat *tower*, which the pinned Mathlib does
not have — it has only the base-change form).  Consequently
`Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent` asks its
caller for no scheme-level descent statement at all.  **Stacks 02VM is not claimed
as an outright theorem.**  Modules
`RequestProject/Crystalline/FinitePresentationFppfLocalOnSource.lean` and
`RequestProject/Audit/FinitePresentationFppfLocalOnSourceGuards.lean`; audit
`LFP_FPPF_LOCAL_ON_SOURCE_AUDIT.md`.  The general (non-split) effectivity input
`ContractedProductQuotients A` is untouched, and Target M remains open.

## Stacks 02VL is proved (round M-CRYS 6K)

The descent hypothesis `FlatIsFppfLocalOnSource` carried by rounds 6E-6H-2 is no
longer a hypothesis: `AlgebraicGeometry.Flat.of_comp_of_surjective` proves
`Flat c → Surjective c → Flat (c ≫ g) → Flat g` (no finite-presentation
hypothesis needed), stalkwise, from the algebraic descent lemma
`Module.Flat.of_faithfullyFlat_scalarTower`.  The three split-locus theorems of
round 6H-2 were restated with it discharged, leaving Stacks 02VM (local finite
presentation is fppf local on the source); round 6L above then removed that
hypothesis from the split locus as well, and those three corollaries were
deleted as duplicates.  Modules
`RequestProject/Crystalline/FlatFppfLocalOnSource.lean` and
`RequestProject/Audit/FlatFppfLocalOnSourceGuards.lean`; report
`FLAT_FPPF_LOCAL_ON_SOURCE_REPORT.md`.  Target M remains open.

## `Hom(A, V) = 0` is derived, not assumed (round M-CRYS 6I)

The last classical *geometric* input of the Mazur-Messing forward direction,
`ProperConstancyIntoVectorGroups A`, is no longer a hypothesis.  It is now
**proved** from the single classical theorem `f_*O_A = O_S`, written on affine
opens (the only form the pinned Mathlib can state, since it has no direct images
of quasi-coherent sheaves):

```text
StructureSheafConstancy A :
  ∀ U : S.Opens, IsAffineOpen U → IsIso (A.hom.appLE U (A.hom ⁻¹ᵁ U) le_rfl)

properConstancyIntoVectorGroups_of_structureSheafConstancy :
  StructureSheafConstancy A → ProperConstancyIntoVectorGroups A

abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy :
  StructureSheafConstancy A → Hom(A, V) = 0
```

over an **arbitrary** base scheme; over an affine base the weaker hypothesis
`IsIso (A.hom.appTop)` suffices.  Ingredients proved on the way: vector groups
are affine over the base (`IsVectorGroupLocally.isAffineHom`), and morphisms into
an affine scheme out of a scheme with a section and a global-sections
isomorphism are constant (`Scheme.eq_comp_of_isIso_appTop`).

Modules `RequestProject/Crystalline/AbelianConstancyAffineBase.lean`,
`RequestProject/Crystalline/AbelianConstancyStructureSheaf.lean` and
`RequestProject/Audit/AbelianConstancyGuards.lean`; report
`ABELIAN_CONSTANCY_HOM_ZERO_REPORT.md`.  **What is proved is the implication
only**: the cohomological theorem `f_*O_A = O_S` for an abelian scheme is not
proved here and remains a named hypothesis, as do the representability boundary,
the general (non-split) effectivity input and Stacks 02VL/02VM.  Target M remains
open.

## Pushouts on the split locus, and the triviality criterion (round M-CRYS 6H-2)

The split-case construction of round 6H below is now joined to the round-6E
packaging.  `Va3.Dieudonne.Messing.SplitVectorExtensions A` — every vector
extension of `A` by a finite locally free vector group admits a bare
scheme-theoretic section — yields, modulo only the two Stacks 02VL/02VM
fppf-local-on-source facts:

```text
contractedProductQuotients_of_split                        : ContractedProductQuotients A
vectorExtensionPushoutRepresentabilityLocallyFree_of_split : the round-6D boundary
vectorExtensionPushoutRepresentability_of_split            : the round-6C boundary
```

Separately, `VectorExtensionByGroup.HomSplitting` (a splitting whose section is
a group homomorphism) is proved to be exactly the datum of triviality:

```text
extClassLF_eq_trivial_iff_nonempty_homSplitting :
  extClassLF X = extClassLF (trivialExtension A K) ↔ Nonempty X.HomSplitting
```

via the explicit isomorphism of extensions `(a, k) ↦ s(a) + i(k)` with inverse
`e ↦ (proj e, e − s(proj e))`.  Modules
`RequestProject/Crystalline/SplitVectorExtensionsPushout.lean` and
`RequestProject/Audit/SplitVectorExtensionsPushoutGuards.lean`; report
`SPLIT_LOCUS_PUSHOUT_REPORT.md`.  **The general (non-split) case, and Target M,
remain open.**

## The contracted product exists on the split locus (round M-CRYS 6H)

The effectivity input above is now **discharged unconditionally whenever the
extension admits a section**:

```text
Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient
  (σ : X.Splitting) (φ : LocallyFreeVectorGroupHom K V) : ContractedProductQuotient X φ
```

in `RequestProject/Crystalline/ContractedProductSplit.lean`.  The quotient is
the actual scheme `A ×_S V`, the quotient morphism is constructed, its
invariance and torsor property are proved, and the affine-faithfully-flat-cover
clause is proved from the actual trivialisation `E ×_S V ≅ K ×_S (A ×_S V)`
together with the new fact that a locally free vector group is affine, flat,
surjective and locally of finite presentation over the base
(`RequestProject/Crystalline/VectorGroupFlatCover.lean`; flatness of
`𝔸(n; S) → S` is absent from the pinned Mathlib and is proved there).  The
quotient is unique up to a canonical isomorphism over the prequotient
(`ContractedProductQuotient.iso`), and the hypothesis is satisfiable — the
trivial extension `A ×_S K` is constructed together with its splitting.

**Exact remaining input, honestly stated**: the *general* effectivity statement
`ContractedProductQuotients A` is still open; round 6H reduces it to the split
locus and identifies the remaining general theorem as effectivity of fppf
descent for affine morphisms (Stacks 0246/02L5), which the pinned Mathlib does
not have.  The two Stacks 02VL/02VM facts also remain.  See
`CONTRACTED_PRODUCT_SPLIT_REPORT.md`.  **Target M is unchanged: open.**

## The blanket rigidity hypothesis is eliminated (round M-CRYS 6F)

The forward direction of the locally-free classification no longer assumes

```text
VectorExtensionHomRigidityLocallyFree U   (i.e. Hom(E, V) = 0 for all locally free V)
```

The corrected theorem is

```text
Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree'
  (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
  (hrep : ExtVecRepresentationLocallyFree H U)
  (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
  IsUniversalMessingVectorExtension U.toMessingVectorExtension
```

proved through: the **now-proved** short five lemma
(`extensionShortFiveLemmaLocallyFree`, torsor/fppf argument), the identification
of the target of any extension morphism with the pushout along the induced
kernel map, the equality of the induced kernel maps obtained from the actual
*injectivity* of the representation, the actual difference morphism
`d : E → V`, and its unique descent through the actual fppf quotient `E → A`
(`descendHom_of_trivial_on_kernel`), for which a general fppf descent of
morphisms with no affineness hypothesis was proved
(`VasiuICM.FpqcDescent.exists_descent_of_fppf`).

**Exact remaining input, honestly stated (Case B).**  Only `Hom(A, V) = 0` for
the actual `A` and the actual locally free vector groups, and even that is
reduced by `abelianToLocallyFreeVectorGroupHomZero_of_constancy` to the
group-free geometric statement `ProperConstancyIntoVectorGroups A` (every
`S`-morphism `A → V` factors through the base).  The pinned Mathlib has no
`f_*O_A = O_S` and no direct images of quasi-coherent sheaves; the audit is in
`ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md`, the verdict in
`M_CRYS_6F_TRICHOTOMY_VERDICT.md`, and the short five argument in
`EXTENSION_SHORT_FIVE_LEMMA_REPORT.md`.  The corrected existence boundary is
`MazurMessingRepresentabilityTheoremLocallyFree'`, which carries no rigidity
clause.  Machine-checked by
`RequestProject/Audit/VectorExtensionDifferenceDescentGuards.lean`.  **Target M
is unchanged: open.**

## M-CRYS 6G — the representing vector group and the Yoneda step

The representing object of `V ↦ Ext(A, V)` is no longer only an abstract input.
`VasiuICM.moduleVectorGroup R M` is the actual group scheme `Spec Sym_R(M)`,
constructed from its proved functor of points, and for a module with a finite
basis it is proved to be an actual vector group
(`VasiuICM.locallyFreeVectorGroupOfBasis`).  Given a natural classification
`Hom(K, −) ≃ Ext(A, −)` stated with the project's actual classifier
`ExtVecClassLF`, the Yoneda step produces an **actual** extension of `A` by `K`
whose classifying map is that bijection, and rounds 6E/6F then give
`AbelianSchemeUniversalVectorExtensionExists A`
(`abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule`).  The remaining
inputs are the two geometric statements of rounds 6E and 6F and the classical
coherent-cohomological classification itself, audited in
`ABELIAN_VECTOR_EXTENSION_H1_SOURCE_AUDIT.md`; no coherent `H¹` machinery exists
in the pinned Mathlib.  Machine-checked by
`RequestProject/Audit/AbelianExtVecH1Guards.lean`.  **Target M is unchanged:
open.**

## M-CRYS 6G-R — finite projective modules, and repository hygiene

Round 6G-R repairs the partial round 6G.  The module
`RequestProject/Crystalline/ModuleVectorGroupBaseChange.lean` carried a real
`sorry` in `gammaOver_restrictBase` (and did not compile at all) while its
documentation advertised a base-change isomorphism that had never been built.
The `sorry` is now proved away from the actual definitions, and the advertised
isomorphism is constructed: `VasiuICM.ModuleVectorGroup.baseChangeIsoModule` is
an actual `GroupSchemeIsoOver` `V(M) ×_{Spec R} Spec R' ≅ V(M')`, with an actual
inverse morphism and actual group-law compatibility.

Specializing it to `R → R_f` (`localizationIsoModule`) and covering `Spec R` by
the basic opens on which a finitely generated projective module becomes free
(`exists_spanning_family_free_localizations`) gives
`VasiuICM.isVectorGroupLocally_moduleVectorGroup` and hence the actual
`VasiuICM.locallyFreeVectorGroupOfFiniteProjective` — a
`LocallyFreeVectorGroup (Spec R)` attached to an arbitrary finite projective
module, with the old basis/finite-free constructors surviving as definitional
specializations.  The source-facing classification datum is correspondingly
replaced by `Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum`, whose
representing module is finite projective rather than globally free, and all its
formal consequences (universal extension, `ExtVecRepresentationLocallyFree`,
`MazurMessingRepresentabilityTheoremLocallyFree'`, the abelian bridge) are
reproved.  Machine-checked by
`RequestProject/Audit/ModuleVectorGroupProjectiveGuards.lean`; details in
`MODULE_VECTOR_GROUP_PROJECTIVE_REPORT.md`.  **Target M is unchanged: open.**

The hygiene defect that hid the `sorry` — an unimported source module — is
fixed: the gate runner now performs a full `lake build` (whose default target
covers every module), and `scripts/check_source_hygiene.py` audits every
`RequestProject/**/*.lean` file, imported or not, for genuine (non-comment,
non-string) `sorry` / `admit` / `axiom` / `unsafe` / `native_decide` /
`@[implemented_by]`, and for `Main declarations` documentation advertising
declarations that do not exist.  It fails the gate run, and it ships with a
self-test (`--selftest`) that plants both defects.

## Reproducibility

* pinned toolchain: `lean-toolchain`; pinned dependencies: `lake-manifest.json`;
* CI entry point: `./scripts/run_semantic_gates.sh` (exits nonzero on any
  unsuppressed violation);
* generated artefacts: `AUDIT/gate_report.md`, `AUDIT/gate_report.json`,
  `AUDIT/axiom_report.md`, `AUDIT/source_scan.txt`,
  `AUDIT/source_hygiene.txt`, `AUDIT/claim592_erasure.md`.

`#print axioms` is retained throughout but is explicitly **unable** to detect
semantic vacuity; Gate G1 is what speaks to that.

## The strongest honest summary

> The repository is a machine-audited, non-vacuous formal specification of the
> corrected Vasiu–Moonen proof obligations.  It contains a substantial verified
> algebraic core.  Every remaining intended Shimura-theoretic assumption is
> named and classified.  The project does **not** prove Vasiu's integral
> canonical model theorem.

# Aristotle3 conflict-file audit

Date: 2026-08-15

This audit compares the 23 same-path files that differ between this project and
`/Users/pencilbard/Downloads/Aristotle3`.  The comparison is declaration- and
dependency-based; no wholesale file replacement is justified.

## Result

The current branch is strictly preferable on every P2-critical conflict.  Its
changes are not cosmetic: they replace supplied ambient/closure/effectivity
data with represented constructions, quotient-indexed chart data, and explicit
flatness/coideal boundaries.  Aristotle3 is an earlier branch and would
regress those corrections if copied over.

| Conflict file | Decision | Reason |
|---|---|---|
| `Audit/GateReport.lean` | keep current | Current gate report tracks the newer represented-closure gates; Aristotle has only shifted line references. |
| `Audit/GateTests.lean` | keep current | Current file contains the represented GL, constructed closure, component, tensor/effectivity, and P2 guards; Aristotle lacks these newer guards. |
| `Audit/Registry.lean` | keep current | Current registry includes the newer source-type registrations and no incompatible declarations were found in Aristotle. |
| `Audit/SourceTypeCensus.lean` | keep current | Current census records the represented/quotient-indexed boundary; Aristotle retains stale generic-ambient wording. |
| `Audit/TrivialAE3Model.lean` | keep current | Current model has the same endpoint plus the newer overlap/source corrections. |
| `Audit/TrivialMoonenModel.lean` | keep current | Current model strictly extends Aristotle's endpoint fixtures with derived-centre and preabelian checkpoints. |
| `Concrete/AffineGroupBaseChange.lean` | keep current | Current adds `ScalarExtensionAlgHom`, quotient base-change bijectivity, and `baseChange_toAffineGroup_flat`; these are used by the P2 flatness adapters. |
| `Concrete/AffineGroupHopf.lean` | keep current | Aristotle's only material difference is less universe-polymorphic `Hom` theorem binders; current is more general and compatible. |
| `Concrete/GenericFibreLocalization.lean` | keep current | Same API; current only carries the newer surrounding namespace/import alignment. |
| `Concrete/HopfIdeal.lean` | keep current | Current adds tensor-sum quotient criteria and surjective-kernel Hopf-ideal construction used by contraction and descent. |
| `Conditional/AE3GlobalReductiveClosure.lean` | keep current | Current preserves explicit `HasHopfClosure`/reductivity boundaries; Aristotle has the older supplier-shaped closure endpoint. |
| `Conditional/AE3NormalizedRootRecovery.lean` | keep current | Current contains the full positive/negative ordered-root and represented-map recovery API; Aristotle is only the initial prefix. |
| `Conditional/AE3PiLocalizationBase.lean` | keep current | Current contains the complete component and overlap localization commutation API; Aristotle is an earlier shorter version. |
| `Conditional/AE3PiSchematicClosure.lean` | keep current | Current adds contraction recovery, flat comultiplication stability, and `PiFlatClosureGroupData`; Aristotle lacks these P2 results. |
| `Conditional/AE3ReductiveOverlapRecovery.lean` | keep current | Current adds represented overlap Hopf-ideal equality; Aristotle only has group equality. |
| `Conditional/AffineAmalgamatedGroup.lean` | keep current | Current adds the corrected effectivity and embedding-closure interfaces; Aristotle has the same supplier boundary without the newer represented adapters. |
| `Conditional/DerivedCentreReductivity.lean` | keep current | Aristotle's longer file is a decorative/assumption-heavy endpoint model. Current intentionally keeps only the honest derived-centre data and proved lemma. |
| `Conditional/IntegralChevalleyRootStrings.lean` | keep current | Current adds the terminal adjacent-unit and closed-immersion API; Aristotle is an earlier shorter prefix. |
| `Conditional/QuotientBaseGeometry.lean` | keep current | Same anti-collapse example; current only includes the latest explanatory checkpoints. |
| `Conditional/VasiuAE3ActualSourceData.lean` | keep current | Aristotle reintroduces unsupported generic-ideal radicality and ambient-source assumptions explicitly removed by the P2 migration. |
| `MoonenClaim592ActualSourceCore.lean` | keep current | Same theorem surface with current corrected-source imports. |
| `MoonenClaim592Core.lean` | keep current | Same corrected endpoint; no Aristotle improvement. |
| `Open/FlatSchematicClosureTarget.lean` | keep current | Current adds localization, torsion-free, Dedekind-flatness, and flat comultiplication stability; Aristotle lacks the actual flatness bridge. |

## Selective Aristotle lessons

Two Aristotle ideas were checked as potentially portable but were not copied into
the conflict files:

1. Its direct-product and morphism-property files are *unique* files, not
   conflict revisions.  They use an older product API and do not improve the
   represented quotient path.  They should be considered separately in a later
   P1/P3 slice.
2. Its longer derived-centre endpoint supplies more fields, but those fields are
   hypotheses (`proper`, finite central kernel, fibrewise closed immersion,
   reductivity), not derivations.  Importing them would undo the project's
   anti-overclaim rule, so the current smaller interface is retained.

No conflict-file replacement or hunk-level backport passed the “strictly more
derived, no new supplier” criterion.  Therefore this audit deliberately merges
zero Aristotle hunks and preserves the current P2 implementation.

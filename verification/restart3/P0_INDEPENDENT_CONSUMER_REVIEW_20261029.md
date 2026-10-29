# Narrow independent P0 consumer review (source-only)

Reviewed 2026-10-29: ActualFiniteProductionV2, ActualSourceFiniteProductionV2,
FiniteTransferDataV3, ModelGeometryBoundaryTestClassV1 and
LIVE_CONSUMER_MIGRATION_V1.patch, together with recovered exact source copies of
SourceFaithfulFiniteLevelTransfer and the named old production consumers.
No compilation, publication, or owner-source edits were performed.

## Semantic result

The new constructors do not derive finite full extension property, nor Mathlib
Smooth on the infinite source. Finite geometry is attached to the literal
quotient `(C.levels H).Q`, using `D.level_le`; `D.allLevelCover` has carrier
`C.model`, projection `(C.levels H).proj`, and structure-map readback to
`C.structureMorphism`. The full generic `C.generic` is not identified with the
finite adjoint generic carrier: `genericProjection_compat` retains the genuine
comparison. Neither of the new actual constructors uses finite EP, an identity
all-level cover, or `ofHasExtensionProperty` on the finite model.

The test-class retag changes only the predicate field, preserving carriers,
structure maps and finite morphisms literally. It does not transport EP from
the old smooth class. `ofSourceFaithful` requires C for the supplied T; its
coverAllLevel, coverHealthy and coverIntegral are genuine explicit premises.
Important scope caveat: the `HealthyRegularTestClass` structure only contains a
predicate and `healthy_of_smooth`. Arbitrary caller-supplied T is not a proof
that the predicate is the full Va3 healthy-regular class. Choosing smoothTestClass
would make coverHealthy demand Smooth of that supplied full cover; the new
constructor does not prove it. Therefore these remain conditional interfaces,
not a construction of source-faithful healthy-regular production.

## Exact same-path quarantine/migration still required

The two-file LIVE_CONSUMER patch is not a complete live-cone migration. It
changes what `StandardModularActualProduction.ActualModularProductionInput`
denotes. The following exact recovered source consumers still use the old
fields or old EP derivations and cannot be compiled unchanged against it:

1. `StandardModularVa3PrimeToPProduction.lean`: `ofPrimeToP` at line192 and its
   readbacks, `honestM1WitnessCorrected` line336, `targetMConclusion_ofPrimeToP`
   line359. Explicit old baseModel_isICM/coverModel_isICM premises remain.
2. `StandardModularVa3PrimeToPFullProduction.lean`: `ofPrimeToPFull` line213,
   full witness line313 and target conclusion line335. Full Smooth bridge
   `baseModel_isICM_full_of_smooth_of_genericIso` line156 is legacy, not a repair.
3. `StandardModularVa3FullObjectPredicate.lean`: the conversion
   `toIsIntegralCanonicalModel_of_smooth` line133 and target consumer line381
   retain hsm on the full model. Especially the negative theorem
   `not_exists_productionInput_baseModel_eq_of_action_nondiscrete` line351
   quantifies the OLD production input and uses `M.baseModel_isICM` line360;
   it must not accidentally be retargeted to the new finite-geometry input.
   Keep valid full-model obstruction statements, clearly with their old scope.
4. `StandardModularVa3CorrectedProducer.lean`: `va3SourceDataProducerCorrected`
   line181 uses `M.transferData_baseEP` line197 and compact-quotient EP descent;
   `va3VCorrected` line215 uses `_of_icm`, `M.va3AmbientICM`, and
   `componentInducedCompactQuotientModel_isICM`. These must be legacy or genuinely
   migrated, not bridged by reintroducing finite EP. Preserve corrected K0,
   H/R/P/G data and non-isomorphic quotient facts.
5. `StandardModularVa3HonestM1Corrected.lean`: final nontriviality and honest
   witness at lines81/101 consume that legacy corrected producer. Quarantine
   with its upstream or replace by genuinely migrated data.

The existing patch already quarantines `StandardModularActualProduction.lean`
(including transferData_baseEP, va3AmbientData, va3AmbientICM and its witness)
and M1Production's indexed full-EP assembly. Its namespace changes must be
propagated through the five files above, their fully-qualified axiom-print
names, and references. No compatibility alias should reconnect the old
finite-EP path to the new public production API.

`StandardModularVa3PrimeToPLevelAudit.lean` imports/opens the old production
namespace and uses `productionBaseModel`; it needs import/name adjustment or
a geometry-only split, but its finite-level non-EP counterexamples must be
preserved, not quarantined as false mathematics. Similarly retain generic
finite-presentation/non-discrete-action obstructions independent of legacy
production input.

The separate LITERAL_SEMANTICS patch only extracts boundary/arithmetic
constants: it intentionally retains old ICM constructors in the old module.
Those are not part of the corrected new import route and should remain labeled
legacy if exposed. A naming migration alone cannot close the missing actual
healthy full-source, finite ambient open/closed and normalization comparisons,
or extensible-pair descent.

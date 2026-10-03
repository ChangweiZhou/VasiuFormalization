# Va3 source-dependency reconciliation

This report reconciles the audit of commit `dde83ac15b1c20276c9f5e0f6dad8430634de9ba` with the checked source tranches published at `2dd18e7ec5f6cf7fc06988c0cd9192f2dfde3edb` and `8edd8cbdf9bfe1be05780ba16a9ff09f1cffc8dc`. It distinguishes actual changed proof bodies from supporting lemmas and unchanged final consumers.

## Actual changed proof bodies

In `RequestProject/Conditional/Va3GaloisComponentDescentCore.lean`:

- `descendedToAmbient_integral` now uses actual fpqc integrality descent. Its proof no longer obtains integrality through the old finite-type/smooth-source route.
- `descendedToAmbient_isNormalization` and `normalizationToDescendedComponent_isIso` now use `descendedComponent_genericFibre_isNormalization`. This is proved from the retained finite-transition tower, finite-stage smoothness, base change and descent. All-level smoothness is not the replacement hypothesis for that chain.
- `RequestProject/Conditional/FullPrimeToPRelativeNormalization.lean` proves `model_isNormalizationInGenericFibre` for the actual full prime-to-p model. Smoothness is used at finite quotients; actual transitions are finite. Its old header sentence saying focused verification was pending is stale: the source was checked and included in the verified publication at `2dd18e7`. That historical sentence is not the verification status.

These changes do not make every remaining consumer of smoothness obsolete. In particular, `descendedToAmbient_locallyOfFiniteType`, `componentInducedTargetModel_smooth`, `descendedGenericComponentNormalization_smooth`, the old `descendedToAmbient_compact_invariant`, and `sourceComponentOverStrict_isLocallyNoetherian` still retain their legacy routes. The valid finite-model theorem `smooth_genericFibreProj_isNormalization_id` remains in the codebase; its use at a finite smooth stage should not be confused with an assumption that the all-level limit is smooth.

## Genuine compact quotient: checked local bypass of T

`Va3CompactQuotientAllLevelCover.lean` constructs both the single-component and component-induced genuine compact-quotient covers, retaining their actual finite-transition presentation and the extension property on the all-level source. The three printed endpoint closures contain only the standard axioms.

`componentInducedCompactQuotientModel_isFiniteLevelOfICM` proves the existing source-faithful finite-level predicate at the genuine compact quotient once its actual generic-fibre identification is supplied. Its proof does not use `Va3CompactQuotientExtensionPropertyDescent` (`T`). The generic identification is an explicit remaining input, not a theorem manufactured from the desired final conclusion.

This is a checked intermediate constructor. The legacy `Va3Lemma623SourceData` still has its `T` field, and `va3Lemma623TransferTheorem` still uses `T`. The final transfer interface has not been replaced. In particular, `targetNormalizationModel_isICM` still supplies the old `IsIntegralCanonicalModel` output along its legacy route.

## Output carrier and action gaps

The existing `targetNormalizationComponentInducedIso` identifies the target normalization with the all-level component coproduct. It does not identify that carrier with the smooth finite compact quotient. A proof of the actual finite generic quotient square is needed before the final source-faithful output can be assembled.

`IsFiniteLevelOfICM`, `Va3Lemma623SourceFaithfulTransferTheorem`, and `TargetMConclusionSourceFaithful` express the intended placement of the all-level extension property and finite-level smooth model. Existing old-to-new conversions are conditional consumers; their existence does not remove the old producer's dependencies.

The fixed-finite-level actions `P.baseGenericAction`, `J.action`, and `H.ambientGenericAction` remain in the legacy interfaces. `AllLevelHeckeSource`, `Va3AllLevelAmbientMorphism`, and `Va3CompatibleLevelRefinement` provide useful all-level or normalizer-scoped components, but no final producer has yet been rewired to replace all those fields with genuine continuous adelic data, level-indexed quotients, and actual maps.

## Other checked support and verification limits

The formal-étale, formal-smooth and field-fibre limit lemmas are checked support. They do not by themselves establish Noetherianity, regularity, healthiness, or the final transfer theorem. The `coverAllLevel_healthy` and `coverAllLevel_integral` source fields remain. The checked inverse-limit integrality theorem is not a global removal of the latter field.

No S2, K-CERT, output O, M1, Target M or other roadmap gate is declared closed by these tranches. The source-interface count remains 0/17 inputs removed and the previously recorded anti-vacuity count remains 12/14. Verification consists of the exact focused source/import/artifact receipts and endpoint axiom logs accompanying the two published commits. No whole-repository build or GitHub CI run is claimed.

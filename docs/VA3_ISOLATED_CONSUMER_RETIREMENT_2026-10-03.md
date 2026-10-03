# Retirement of isolated all-level consumers

Two source files remove nine obsolete declarations. This removes dead obligations to make an infinite-level component finite type or locally Noetherian. It adds no hypothesis and does not prove local Noetherianity or healthiness of an infinite-level object.

## Exact removals

Va3GaloisComponentDescentCore removes:
- descendedToAmbient_locallyOfFiniteType
- descendedToAmbient_locallyQuasiFinite
- descendedToAmbient_isFinite

The live integrality proof already uses direct fpqc descent of integrality. It does not need the removed finite-type chain.

Va3ComponentNormalization removes:
- sourceComponentOverStrict_isLocallyNoetherian
- sourceComponentOverStrict_locallyConnectedSpace
- sourceComponentOverStrictComponents
- sourceComponentOverStrictComponents_cover
- descendedComponentOverStrictComponents
- descendedComponentOverStrictComponents_cover

A full Lean-source search found no remaining references to the removed names. The actual strict base-change schemes and comparison isomorphisms remain. The finite-quotient route remains through compactQuotientModelOverStrict_isLocallyNoetherian, compactQuotientModelOverStrictComponents, and strictHenselianCompactQuotientComponentComparison_of_maps. This respects Va3's use of finite quotients in §3.2.3 and §3.4.1 without imposing finite type on the full tower.

## Verification

Four focused modules passed on their exact current source and recursive project import hashes: Va3GaloisComponentDescentCore, CorrectedPreabelianTransferSourceData, Va3ComponentNormalization, and Va3CompactQuotientAllLevelCover. Their eighteen printed axiom closures contain only propext, Classical.choice, and Quot.sound. Six existing style warnings remain across the two changed modules. The source-data and compact-cover consumers have no warnings. Sanitized receipts and exact logs are in verification/va3-consumer-retirement-20261003/.

This is a scoped check, not a whole-repository build or GitHub CI result.

## Remaining mathematical boundary

The live sourceComponent_smooth field remains, with smoothness consumers and old normalization/ICM output routes. The full-group fixed-finite-level P/J actions and the finite-quotient extension-property interface T remain unresolved. The correctly carried compact-quotient output still requires its actual generic identification. The new concrete invariant-localization and generic-fibre comparison drafts are outside this payload.

No source-field count, S2, K-CERT, output O, M1, or Target M gate closes here. The source-faithful all-level cover keeps EP upstairs; this retirement does not assert EP of a finite quotient.

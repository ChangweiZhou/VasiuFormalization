# Iteration 5: checked tower-geometry checkpoint

This checkpoint publishes verified work accumulated after `dde83ac15b1c20276c9f5e0f6dad8430634de9ba` (2026-10-02 14:27 UTC). It is a scoped mathematical checkpoint, not completion of S2, K-CERT, M1, Target M, or the source-faithful transfer.

## Checked mathematics

- Actual fpqc descent of affine and integral morphisms, with the integrality proof used by `descendedToAmbient_integral`.
- Relative integral closure and normalization through actual affine-transition inverse limits, retained finite-transition tower presentations, and their updated normalization consumers.
- Actual all-level ambient morphism and level-aware Hecke translation helpers. The full legacy P/J production endpoint has not been replaced.
- Actual cofiltered integral-limit theorem and finite-stage compact-projection integrality. The normalization source records a genuine finite-stage presentation instead of assuming projection integrality.
- Compatible compact-open refinements, their cofinality, and translated maps between actual finite quotients.
- Formal etaleness through actual algebra and affine scheme colimits; actual compact-tower affine charts are formally smooth over the arithmetic base.
- Actual finite-etale-limit fibres are reduced and zero-dimensional, and every structure-sheaf stalk of those fibres is a field.

The included `CHECKED_SOURCES.json` and `COMPILE_RECEIPTS.json` record exact source, recursive input, artifact and log hashes for each changed checked module. Full compiler logs are included. No global semantic audit, whole-project build, or CI run is asserted.

## Remaining obligations

The actual local ind-finite-etale Noetherianity theorem remains open. Formal smoothness here does not imply finite presentation, regularity, or membership in the arbitrary healthy-regular test class. Healthiness and the source-faithful output correction remain separate obligations. Legacy fixed-finite-level whole-group action fields and finite-quotient extension-property/source-interface issues have not been globally removed by the supporting all-level lemmas.

The changed modular `StandardModularVa3BaseModelQuotient` producer has an incomplete recovered compiled prerequisite cone. Its source adaptation is not included in this checked-only checkpoint, and broader constructor compatibility remains explicitly unchecked. Fresh Noetherianity proof drafts are excluded. This checkpoint does not claim that all downstream producers compile against the newer source interfaces.

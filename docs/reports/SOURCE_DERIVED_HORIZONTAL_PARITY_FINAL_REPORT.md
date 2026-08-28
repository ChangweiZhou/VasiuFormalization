# Source-derived horizontal parity final report

## Completed

1. Distinguished the old conjugated `rawFracLocalMap` from the actual extension.
2. Constructed `actualFracLocalMap` by fraction-field lifting of the injective map of prime localizations.
3. Proved `actualFracLocalMap_algebraMap`.
4. Proved `actualFracLocalMap_eq_rawFracLocalMap` by fraction-field uniqueness.
5. Proved `actualFractionField_square_commutes` and actual root transport.
6. Proved `rootB_squareclass_actual` from the localized odd square class.
7. Proved `dA_ne_zero`.
8. Proved `exists_adjustedRoot_at_horizontal_localization` with coefficient expressed through the target localization.
9. Proved `adjustedLocalRoot_mem_normalLocalization_actual`, retaining the square equation in the localized normal ring.
10. Proved `horizontalGenerator_mem_targetMaximalIdeal` from lying over.
11. Local étaleness remains represented by the narrow one-algebra `EtaleAwayToPrimeLocalizationPackage`; no tower or parity conclusion is stored in it.
12. Proved `quadratic_oddMultiplicity_not_etaleAway_actual` and `horizontalEven_of_etaleAwayUniformizer_sourceDerived`.

## Remaining atomic standard input

- `EtaleAwayToPrimeLocalizationPackage`: étaleness passes from a principal open to corresponding prime localizations where the inverted element is a unit.

## Verification

The project builds successfully. The source module contains no `sorry`, `admit`, custom axiom, `unsafe`, or `implemented_by`. The principal parity theorem is checked below with `#print axioms`; its only dependencies beyond kernel logic are the explicitly supplied standard localization package and ordinary Mathlib axioms.

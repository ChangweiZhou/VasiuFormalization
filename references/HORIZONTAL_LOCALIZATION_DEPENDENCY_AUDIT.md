# Horizontal-localization dependency audit

## Current interface

`ActualHeightOneQuadraticLocalizationInput.localize` is not a primitive
height-one localization interface.  For each quadratic generic fibre, vertical
element, horizontal prime, odd multiplicity hypothesis, and étale-away
hypothesis, it already returns a `LocalOddSquareclassWitness`.

That witness supplies all of the following application-specific conclusions:

- `qA`: the localized prime element;
- `u`: the adjusted unit factor;
- `y`: the adjusted root in the target local ring;
- `qA_prime`: primality of the localized element;
- `residueField`: the required residue-field hypothesis;
- `qA_mem`: membership in the target maximal ideal;
- `u_unit`: the unit assertion;
- `square_eq`: the adjusted-root square equation;
- `etale`: local étaleness.

Thus `localize` already contains nearly the entire UFD-factorization,
lying-over, localization, normality pullback, adjusted-root, and local étaleness
construction needed by the horizontal contradiction.

## Accurate classification of declarations

- `exists_local_odd_squareclass` is a **conditional wrapper** around
  `ActualHeightOneQuadraticLocalizationInput.localize`; it does not derive the
  local odd square class from UFD factorization.
- `exists_local_root_sq_prime_mul_unit_of_odd_multiplicity` is a **conditional
  projection wrapper** around the supplied witness fields `y` and `square_eq`.
- `adjustedLocalRoot_mem_normalLocalization` is a **conditional projection
  wrapper** and currently proves only `Nonempty B`, because `y : B` is already
  supplied by the witness.  It does not use integrality or normality to pull a
  fraction-field root into `B`.
- `quadratic_oddMultiplicity_not_etaleAway` is a **verified contradiction
  assembly conditional on the conclusion-bearing localization input**.  Its
  final use of `no_square_eq_prime_mul_unit_of_etale_localization` is genuine,
  but all application-specific local data are supplied by `localize`.
- `horizontalEven_of_etaleAwayUniformizer_actual` is a **verified conditional
  parity wrapper**, not a source-derived horizontal-localization theorem.

## Reporting rule

Until the conclusion-bearing interface is replaced by primitive localization,
lying-over, normality, fraction-field comparison, and étale base-change data,
none of this path should be labelled “actual” or “source-derived” in coverage
reports.  The existing names are historical and do not change this
classification.

## Remaining deconditioning obligations

A source-derived path must still prove, rather than package:

1. odd local square-class factorization in `Localization.AtPrime (span {q})`;
2. construction of the adjusted root in the localized fraction field;
3. pullback of that root into the normal target localization;
4. local étaleness from étaleness away from the vertical uniformizer; and
5. propagation of étaleness away from the vertical prime through localized
   tame invariants and selected factors.

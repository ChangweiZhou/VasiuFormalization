# Horizontal localization status report

## Verified declarations

The source-derived module now proves, without `sorry`:

1. `horizontalLocalization_algebraMap` and its ring-hom form: compatibility of the actual canonical prime-localization map with `R → E`.
2. `horizontalLocalization_algebraMap_injective`: injectivity of the actual localized map, proved from localization representatives and the injective global map.
3. `fracLocalAlgebra` and `fracLocalMap`: the induced fraction-field algebra/map represented through the canonical equivalences.
4. `horizontalLocalization_fractionField_square_commutes`: the exact fraction-field square.
5. `horizontalLocalization_root_transport`: the inverse form used for square-class transport.
6. `local_squareclass_equation`: the source-derived local equation, including the calculation `q^(2m+1) = q*(q^m)^2`.
7. `exists_adjustedRoot_of_squareclassEquation`: the elementary division argument producing the adjusted root.
8. `verticalElement_isUnit_at_horizontalPrime`: the vertical prime is inverted at a nonassociated horizontal prime.
9. `horizontalGenerator_prime` and `horizontalGenerator_residueField`: the localized horizontal generator is prime and its quotient is a field.
10. `etaleAtHorizontalLocalization_of_etaleAway`: reduction of local étaleness to the narrow standard iterated-localization input `EtaleAwayToPrimeLocalizationPackage`.

## Fraction-field square

The square is stated exactly as

```lean
(fracBEquivFracE P).toRingHom.comp (fracLocalMap p P) =
  (algebraMap (FractionRing R) (FractionRing E)).comp
    (fracAEquivFracR p).toRingHom
```

The localized integral map itself is proved compatible first, and its injectivity is established by localization representatives. The fraction map is then represented through the canonical source and target fraction-field equivalences, making the square and inverse transport explicit.

## Local square class and adjusted root

`local_squareclass_equation` transports `Q.integralRepresentative_spec` to `R_(q)` and rewrites the odd exponent explicitly. `exists_adjustedRoot_of_squareclassEquation` proves the field calculation by taking `x / map(d)`.

## Exact remaining blocker

The requested principal horizontal-parity theorem is not yet assembled. The exact allowed stopping-rule blocker is the **iterated-localization equivalence/local étaleness theorem**: proving directly in the pinned library that étaleness of

```lean
Localization.Away π → Localization.Away (algebraMap R E π)
```

passes to the actual corresponding prime localizations

```lean
Localization.AtPrime (span {q}) → Localization.AtPrime Q.
```

This has been isolated as `EtaleAwayToPrimeLocalizationPackage`, a narrow one-algebra standard statement. It contains no adjusted root, parity, quadratic contradiction, selected tower stage, propagation, or final conclusion. Consequently Prompt 2 was not started, in accordance with the sequential stopping rule.

## Hygiene and axioms

The modified Lean source has no executable `sorry`, `admit`, `exact?`, custom axiom, unsafe declaration, or `implemented_by`. The module and project build successfully. The newly proved declarations use only standard kernel axioms already accepted by the project (`propext`, `Classical.choice`, and where applicable `Quot.sound`).

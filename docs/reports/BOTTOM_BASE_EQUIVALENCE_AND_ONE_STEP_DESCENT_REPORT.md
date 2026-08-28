# Bottom-base equivalence and one-step descent report

## Generic base-map equality

`RequestProject/Conditional/LocalizationBaseRestriction.lean` proves
`localizationBaseMap_comp_equiv`. It applies
`IsLocalization.ringHom_ext (Submonoid.powers π)` to the two ring maps from
`Localization.Away π`. After precomposition with the map from `R`, equality is
the calculation given by the two scalar towers and `e.commutes`.

It packages this as
`AlgEquiv.restrictScalarsLocalizationOfTower`, using the pinned signature
`AlgEquiv.ofRingEquiv (f := e.toRingEquiv) ...`.

## Scalar towers

For the canonical upper localization `BπA`, the proof installs:

- `R → Rπ → Aπ`;
- `SemilocalStage i → Aπ → BπA`;
- `R → SemilocalStage i → BπA`;
- `R → Aπ → BπA`;
- `R → Rπ → BπA`;
- `R → SemilocalStage (i+1) → BπA`.

For `BπR`, it installs `R → Rπ → BπR` and
`R → SemilocalStage (i+1) → BπR`. The `Rπ → BπA` algebra map is explicitly the
composite through `Aπ`, preventing competing inferred structures.

## No upper-localization induction

No induction is performed on `BπA` or `BπR`. The only equality needed to
restrict the existing equivalence is equality of maps whose source is the base
localization `Rπ`; localization ring-hom extensionality reduces it directly to
an equality on `R`.

## Bottom-base equivalence

`localizedAdjacentTargetEquivOverBottom` sets
`eB := localizedAdjacentTargetEquiv i π` and applies
`AlgEquiv.restrictScalarsLocalizationOfTower`. Its underlying ring equivalence
and bottom algebra-map formula are recorded by:

- `localizedAdjacentTargetEquivOverBottom_toRingEquiv`;
- `localizedAdjacentTargetEquivOverBottom_algebraMap`.

## Canonical invariant calculation and one-step descent

`etaleAway_descends_one_adjacentStage` performs the invariant calculation on

```lean
BπA = Localization.Away
  (algebraMap (SemilocalStage i) (SemilocalStage (i+1))
    (algebraMap R (SemilocalStage i) π)).
```

It obtains localized invariance from `L.localized_isInvariant`, proves
injectivity only for `Aπ → BπA`, and restricts the same localized action from
`Aπ` to `Rπ`. It then constructs the fixed-subalgebra equivalence.

Only étaleness and module-finiteness are transported from `BπR` to `BπA` via
`localizedAdjacentTargetEquivOverBottom`. The invariant action itself is not
transported. The proof applies `F.fixed_etale` using
`localizedAdjacentCard_isUnit`, then transports étaleness back through the
fixed-subalgebra equivalence to conclude one-step descent.

## Axioms

The following declarations all report exactly
`[propext, Classical.choice, Quot.sound]`:

- `localizationBaseMap_comp_equiv`;
- `AlgEquiv.restrictScalarsLocalizationOfTower`;
- `localizedAdjacentTargetEquivOverBottom`;
- `etaleAway_descends_one_adjacentStage`.

## Build and hygiene

`lake build` completed successfully (8100 jobs).

The requested source scan

```text
rg -n '^\s*(sorry|admit)\b|\bunsafe\b|implemented_by' RequestProject
```

returned no matches.

The pre-existing resolved search artifact remains separately at
`RequestProject/Conditional/LocalizedTameInvariant.lean:219`:

```lean
all_goals try exact?;
```

It is not a `sorry`, `admit`, unsafe declaration, or unverified implementation.

# Constructed `H₀' → H'` π-closure input — implementation report

Date: 2026-08-15

Scope: the finite-free represented ambient, its bialgebra-level base change,
and the connection from the constructed `HPrime` to the π-localized schematic
closure library.

Source: Adrian Vasiu, *Integral canonical models of Shimura varieties of
preabelian type*, arXiv `math/0307098v1`, §§4.3.5 and 4.3.6(3).  The source
identity that `H'` is the pullback of `H₀'`, and the use of its schematic
closure inside `GL(M)`, are `SOURCE_EXACT`; choosing a basis to realize the
finite-free ambient as a represented `GL_n` is a `FORMALIZATION_CHOICE`.

## Outcome

`RequestProject/Conditional/AE3ConstructedPiClosure.lean` removes the
independently selectable generic Hopf ideal from this path.  Starting from
`PiLocalizedAE3Group.FreeSourceData`, the dependency is now

```text
H0Prime
  └─ closed-subgroup base change ──> HPrime
       └─ transport through ambientGenericEquiv ──> genericIdeal
            └─ π-localized contraction ──> schematicClosureIdeal.
```

The one-field structure `AE3ConstructedPiClosureData` carries only

```text
ambientGenericEquiv :
  O(AmbientPrime) ≃ₐc[R[1/π]] O(D.AmbientGroup ×_R R[1/π]).
```

It carries no generic ideal, generic subgroup, contraction, or closure
subgroup.  The comparison is deliberately a `BialgEquiv`, because transporting
a closed affine subgroup must preserve the represented group structure, not
only the underlying affine scheme.

## Constructed objects and theorems

- `genericIdeal` is
  `HopfIdeal.map ambientGenericEquiv.toBialgHom HPrime.ideal`.
- `genericIdeal_toIdeal` exposes the corresponding ordinary ideal map.
- `genericSubgroup` packages that transported Hopf ideal as an actual closed
  subgroup of the localized ambient.
- `toAE3PiClosureSource` fills the older π-closure input with this constructed
  ideal; it does not accept a second ideal from the caller.
- `closureInput` is the concrete `PiGenericFibreSubgroupData` obtained from
  that source, and `closureInput_genericFibre` proves that extension of its
  contracted ideal recovers exactly `genericIdeal.toIdeal`.
- `schematicClosureIdeal` is the contraction of the transported `HPrime`
  ideal to `D.AmbientGroup.Coord`.
- `HasHopfClosure` names the remaining coideal-descent evidence about this
  constructed ideal.  Given such evidence, `closedSubgroup` constructs an
  actual closed subgroup of `D.AmbientGroup`, and `closedSubgroup_ideal` proves
  that its underlying ideal is exactly `schematicClosureIdeal`.

The generic-fibre recovery, saturation, counit compatibility, antipode
compatibility, and injectivity of the quotient comparison come from
`AE3PiSchematicClosure.lean`; they are theorems about the constructed
contraction rather than fields of this adapter.

## Represented `GL` base change

The parallel concrete milestone in
`RequestProject/Concrete/GeneralLinearBaseChange.lean` constructs

```text
coordinateBaseChangeBialgEquiv :
  S ⊗[R] Coordinate n R ≃ₐc[S] Coordinate n S
```

after proving preservation of counit and comultiplication.  This establishes
that the determinant-localized coordinate Hopf algebra representing `GL_n`
commutes with scalar extension as an affine group.  Together with a chosen
basis in `FreeSourceData`, this supplies the actual finite-free ambient in
which `H0Prime` and the constructed `HPrime` live.

## Exact remaining boundaries

This milestone does **not** close Target O.

1. `VasiuAE3ActualSourceData.AmbientGroup` is still independently packaged.
   Therefore `ambientGenericEquiv` remains a supplied Target-O comparison.
   The new canonical represented-`GL` base-change equivalence is not yet used
   to construct this field throughout the corrected-AE.3 packages.
2. `HasHopfClosure` is not proved here.  The π-localized closure library proves
   coideal descent from flatness of the contracted quotient and flatness of the
   prescribed generic subgroup, but those two flatness statements are not
   established by this adapter.
3. No reductivity theorem is proved, and the component, overlap, global
   amalgamation, and strict-henselian descent packages have not been migrated
   onto this constructed closure.
4. The equality of the algebra map `R₀ → R` with the source
   strict-henselization map belongs to the separate source-extension package;
   no decorative equality field is stored in this adapter.

Accordingly, the constructed generic ideal and schematic-closure ideal are
exact relative to `ambientGenericEquiv`, while the overall adapter remains a
`TYPE_FAITHFUL_BLUEPRINT`.  Target M is unchanged: no intended Shimura object
instantiates the final endpoint.

## Regression requirements

The semantic regression suite must keep the following facts load-bearing:

- represented `GL_n` scalar extension is a `BialgEquiv` backed by counit and
  comultiplication proofs;
- `AE3ConstructedPiClosureData` has exactly the single
  `ambientGenericEquiv` field;
- `genericIdeal` is built with `HopfIdeal.map` from the constructed `HPrime`;
- the closure input and schematic-closure ideal are definitions, and
  `closedSubgroup_ideal` identifies the evidence-indexed subgroup with that
  contraction;
- no `IsFractionRing`, fraction-field generic fibre, or independently chosen
  localized ideal enters this π-localized module.

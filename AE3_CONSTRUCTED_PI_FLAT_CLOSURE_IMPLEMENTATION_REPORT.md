# Constructed π-flat-closure adapter report

Date: 2026-08-15

## Implemented milestone

`RequestProject/Concrete/AffineGroupBaseChange.lean` adds
`AffineGroupHopf.ClosedSubgroup.baseChange_toAffineGroup_flat`.  For a closed
subgroup `H` over `R`, an `R`-flat coordinate algebra for `H` yields an
`S`-flat coordinate algebra for `H.baseChange S` along any algebra map
`R → S`.  The proof uses Mathlib's flat-module base-change theorem and the
existing quotient comparison `baseChangeQuotAlgEquiv`; it assumes no flatness
of the ring map.

`RequestProject/Conditional/AE3ConstructedPiFlatClosure.lean` applies this to
the constructed `H₀' → H'` path.  Its declarations are:

- `AE3ConstructedPiClosureData.H0PrimeFlat`, the explicit hypothesis that the
  actual coordinate algebra of `H0Prime` is flat over `R₀[1/π]`;
- `genericQuotientEquiv`, the algebra equivalence from the constructed
  `HPrime` coordinate algebra to the generic quotient used by the contraction;
- `genericFibreFlat_of_H0PrimeFlat`, which transports `H0PrimeFlat` first to
  `HPrime` and then across the ambient comparison;
- `flatClosureDataOfH0PrimeFlat`, which feeds that derived generic flatness to
  the existing π-flat-closure constructor.

The focused compile of the adapter and its defining flatness bridge passed.

## Remaining boundary

This milestone does not prove `H0PrimeFlat`.  It also does not prove flatness
of the contracted integral quotient
`Module.Flat D.R (C.closureInput ...).closureQuotient`; that remains the sole
additional flatness argument of `flatClosureDataOfH0PrimeFlat`.

Accordingly, the constructed path still has no unconditional Hopf closure or
flat schematic closure.  No fibre reductivity or reductivity result is proved.
The supplied ambient `BialgEquiv` remains a separate Target-O boundary.

# Fully represented π-closure implementation report

Date: 2026-08-15

## Implemented milestone

`RequestProject/Conditional/AE3RepresentedPiClosure.lean` constructs the
π-localized closure input without using `VasiuAE3ActualSourceData` and without
accepting an ambient comparison as a structure field.

For `FreeSourceData G`, `integralAmbient` is the represented
`GL_G.Index/R`.  The localized source ambient and the localization of this
integral ambient are each canonically equivalent to the direct represented
`GL_G.Index/R[1/π]`.  `ambientGenericEquiv` is their composite, built from two
applications of `coordinateBaseChangeBialgEquiv`; it is a definition, not an
input.

The module then constructs:

- `genericIdeal`, by transporting the actual `HPrime.ideal`;
- `closureInput` and `schematicClosureIdeal` by π-localized contraction;
- `closureInput_genericFibre`, recovering the transported generic ideal;
- `HasHopfClosure` and `closedSubgroup` for explicit coideal evidence;
- `H0PrimeFlat`, the exact coordinate-ring flatness proposition;
- `H0PrimeFlat_of_smooth`, using Mathlib's `Algebra.Smooth.flat`;
- `genericFibreFlat_of_H0PrimeFlat`, by closed-subgroup base change and
  quotient transport;
- `flatClosureDataOfH0PrimeFlat`, retaining explicit flatness of the
  contracted integral quotient.

`RequestProject/Audit/AE3RepresentedPiClosureGate.lean` is the focused
environment-level regression guard for these construction roots and the
remaining flatness boundary.

## Remaining boundary

This milestone does not prove smoothness of `H0Prime`, so `H0PrimeFlat`
remains conditional.  It also does not prove
`Module.Flat R closureInput.closureQuotient`.  Thus the Hopf closure and flat
closure remain conditional, and no reductivity theorem is claimed.

The supplied ambient comparison has been eliminated on this fully represented
closure path only.  Legacy corrected-AE.3, component, overlap, and global
packages still carry independently packaged ambients and require later
migration.

# Corrected AE.3 overlap-group implementation

Date: 2026-08-14.  This report records Prompt 7 of the reduced-base AE.3
architecture inversion.

## Implemented objects

`RequestProject/Conditional/AE3OverlapGroups.lean` works over the literal
pairwise overlap

```text
R_ij       = R / (I_i + I_j),
N_ij       = nilradical R_ij,
R_ij,red   = R_ij / N_ij.
```

The two component closures from Prompt 6 are base-changed from `R/I_i` and
`R/I_j` to `R_ij`.  `CommonAmbientData` identifies their represented
ambients with one actual affine group over `R_ij`; `LeftOverlapGroup` and
`RightOverlapGroup` are actual closed subgroups of that common ambient.
Their reductions are constructed by base change to `R_ij,red`.

`overlapNilradical_isNilpotent` derives nilpotence from noetherianity using
`IsNoetherianRing.isNilpotent_nilradical`.  The caller supplies neither the
nilradical nor an exponent nor a nilpotence witness.

## Deliberate theorem boundary

The source argument has two distinct steps and the formal interface preserves
that distinction:

1. `ReducedEqualityData` supplies equality only after reduction;
2. `NilpotentThickeningRecoveryTheorem` is the named SGA3 theorem carrying
   equality back across the nilpotent thickening.

`fullOverlapEquality` consumes both steps and the derived nilpotence.  Thus the
final equality over `R_ij` is not smuggled into a reduction hypothesis.

## Verification

The module builds under the pinned Lean/Mathlib toolchain.  The semantic
regression guard checks that the overlap ring is `R/(I_i+I_j)`, that
nilpotence is derived, and that the recovery structure has no caller-selected
nilradical, exponent, nilpotence, or full-equality field.

This is a source-faithful blueprint layer, not a first-principles proof of the
SGA3 nilpotent-thickening theorem.

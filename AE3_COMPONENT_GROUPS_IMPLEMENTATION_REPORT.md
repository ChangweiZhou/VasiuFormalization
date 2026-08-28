# AE.3 component-group implementation report

Date: 2026-08-14

Scope: Target-O architecture inversion, Prompt 6

## Outcome

`RequestProject/Conditional/AE3ComponentGroups.lean` connects the
source-exact component ideals and quotient rings to the Prompt-5 group spine:

```text
H' over R[1/π]
        |
        v
H'_(R/I_i)[1/π]                         constructed

H_i' over R/I_i                            source closure datum
        |
        v
(H_i')_(R/I_i)[1/π] = H'_(R/I_i)[1/π] transported Hopf-ideal equality
```

## Load-bearing component family

The module is indexed by
`QuotientBaseGeometry.ComponentIdealFamily R Index`, not by an arbitrary
function `Index → Ideal R`.  Thus the same datum used to form every quotient
also carries:

- the concrete condition that each `I_i` is an intersection of minimal
  (codimension-zero) primes;
- the literal cover equation `⨅ i, I_i = ⊥`.

`component_iInf_eq_bot` and `componentIdeal_isCodimensionZero` expose those
existing fields.  No duplicate compatibility proposition is introduced.

## Constructed generic component

The canonical map

```text
R[1/π] → (R/I_i)[1/π]
```

from `AE3PiLocalizationBase.lean` installs the algebra structure used by
affine-group base change.  `ComponentGenericAmbient` and
`ComponentGenericGroup` are definitions obtained from `AmbientPrime` and
`HPrime`; the latter's ideal is definitionally the base-changed Hopf ideal.

No declaration in this module mentions `IsFractionRing`, `genericFibre`, or
`toGenericFibre`.

## Integral local closures on the correct base

`ComponentClosureData` carries, for each component:

- `LocalAmbient i`, an actual finite-type affine group over `R/I_i`;
- `HLocal i`, an actual closed subgroup of that ambient;
- a bialgebra equivalence identifying the localized local ambient with the
  constructed component generic ambient;
- equality of the localized local Hopf ideal, transported through that
  equivalence, with the constructed generic component ideal.

Consequently `LocalCoordinateAlgebra i` is the coordinate algebra of the
represented subgroup itself and inherits its `CommRing`, `Algebra (R/I_i)`,
Hopf-algebra, and finite-type instances.  There is no parallel arbitrary
coordinate-algebra carrier and no type-equality field.

## Exact boundary

The local ambient and local closure remain source data.  Constructing them
from `GL(M)` and proving the Zariski-closure comparison are unavailable
scheme-theoretic mathematics in the current library.  The two comparison
fields are nevertheless indexed by the actual quotient/localization rings,
actual represented affine groups, and actual Hopf ideals.  This is therefore a
`TYPE_FAITHFUL_BLUEPRINT`, not a first-principles closure proof.

The older fields of `VasiuAE3ActualSourceData` over the global ring `R` remain
only for compatibility with the protected legacy endpoint.  The corrected
component carrier introduced here is what Prompts 7 and 8 will consume.

## Regression protection

The Prompt-6 gate fails if:

- `ComponentClosureData` ceases to depend on `ComponentIdealFamily`;
- `LocalAmbient` stops living over the actual quotient `R/I_i`;
- a constructed generic object or coordinate algebra becomes a structure
  field;
- component generic groups stop using affine-group/closed-subgroup base
  change;
- the local generic comparison stops using `HopfIdeal.map`;
- fraction-field generic-fibre machinery enters the module.

The focused module and the 8,082-job gate regression suite build under the
pinned Lean 4.28 toolchain, with all 30 expectations met.

## Next dependency

Prompt 7 will base-change both local closures to
`R/(I_i+I_j)`, define the overlap nilradical and reduced quotient there, derive
nilpotence from noetherianity, and separate reduced-fibre equality from
equality across the nilpotent thickening.

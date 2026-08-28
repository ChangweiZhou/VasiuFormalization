# AE.3 represented component π-closure implementation report

Date: 2026-08-15

## Scope

This milestone moves the represented finite-free `GL` and π-contraction
path onto each actual component base `R / I_i` from
`ComponentIdealFamily`.  It is deliberately chartwise.  It does not prove
that the chart contraction is the base change of the global contraction, and
it does not complete corrected AE.3 or roadmap package P2.

The implementation is in:

- `RequestProject/Conditional/AE3ComponentPiRegularity.lean`;
- `RequestProject/Conditional/AE3RepresentedComponentPiClosure.lean`.

## Derived component-base geometry

For a component ideal that is an intersection of minimal primes,
`IsCodimensionZeroComponentIdeal.isRadical` proves that the ideal is radical,
and `IsCodimensionZeroComponentIdeal.isReduced_quotient` gives
`IsReduced (R / I_i)`.  The family-facing theorem is
`ComponentIdealFamily.isReduced_componentBase`.

The general theorem
`IsCodimensionZeroComponentIdeal.quotient_mk_mem_nonZeroDivisors` says that a
non-zero-divisor of `R` remains a non-zero-divisor after quotienting by such a
component ideal.  Its proof uses primality of every minimal prime and
disjointness of a minimal prime from `nonZeroDivisors R`.

Consequently,
`ComponentIdealFamily.pi_mem_nonZeroDivisors_componentBase` derives

```text
algebraMap O (R / I_i) π ∈ nonZeroDivisors (R / I_i)
```

from `[IsDomain O]`, `[Algebra O R]`, `[Module.Flat O R]`, and
`Irreducible π`.  No flatness hypothesis on `R / I_i` over `O` is added.
Noetherianity of the component quotient is supplied by Mathlib's standard
quotient instance from `[IsNoetherianRing R]`.

## Represented chartwise construction

For every chart `i`, namespace `AE3RepresentedComponentPiClosure` defines:

- `chartBase i := R / I_i` and its π-localization `chartPiBase i`;
- `integralAmbient i`, the represented coordinate-Hopf `GL_G.Index` over the
  chart base;
- `ambientGenericEquiv i`, a canonical `BialgEquiv` from the constructed
  component generic ambient to the generic fibre of `integralAmbient i`;
- `genericIdeal i`, the actual component generic subgroup ideal transported
  through that equivalence;
- `closureInput i`, a `PiGenericFibreSubgroupData` whose reducedness and
  π-regularity are the derived component theorems above;
- `schematicClosureIdeal i`, the contraction of `genericIdeal i` to the
  represented integral chart ambient.

The localized ambient comparison is constructed by composing
`AffineGroupHopf.baseChangeTowerBialgEquiv` with the canonical represented-GL
`GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv`s.  It is not a
caller-selected comparison field.

`closureInput_genericFibre i` proves that extending the contracted ideal
recovers exactly the transported component generic ideal.  `HasHopfClosure i`
is the existing concrete coideal-descent condition
`PiContractedClosureData (closureInput i)`, and `closedSubgroup i h` constructs
the chart subgroup only when such evidence is supplied.

## Flatness transport

`genericQuotientEquiv i` identifies the coordinate quotient of the constructed
component subgroup with the generic quotient used by the chart contraction.
`genericFibreFlat_of_H0PrimeFlat` then transports flatness in three steps:

1. from the actual `H0Prime` coordinate algebra to `HPrime`;
2. from `HPrime` to the component generic subgroup by base change;
3. across `genericQuotientEquiv i` to the quotient in `closureInput i`.

Thus generic-quotient flatness on every component follows from the existing
explicit `AE3RepresentedPiClosure.H0PrimeFlat` hypothesis.  It is not an
additional component hypothesis.

`flatClosureDataOfH0PrimeFlat` assembles the existing flat Hopf-closure package
only after the caller also proves

```text
Module.Flat (R / I_i) (closureInput i).closureQuotient
```

That contracted-quotient flatness is not proved by this milestone.

## Exact remaining boundary

The following are still open:

- flatness of the actual `H0Prime` coordinate algebra, unless supplied or
  obtained from a future smoothness proof;
- Hopf coideal descent for each contracted chart ideal, equivalently the
  evidence needed by `HasHopfClosure i`;
- flatness of each contracted integral chart quotient;
- reductivity of the resulting component closures;
- comparison of chart contraction with base change of the global contraction;
- pairwise-overlap compatibility and nilpotent-thickening recovery;
- global effectivity/descent and migration of the corrected-AE.3 and legacy
  consumers.

No `IsReductiveClosure`-style predicate was added.  In particular, this report
does not claim reductivity, P2 completion, Target O, or the final Vasiu theorem.

## Verification status

`AE3ComponentPiRegularity.lean` passed its focused Lean check.  The command

```text
lake env lean RequestProject/Conditional/AE3RepresentedComponentPiClosure.lean
```

also exits successfully.  It emits three unused-section-variable linter
warnings and no errors.  Its tower dependency scopes an 800,000-heartbeat
allowance to the single definition `baseChangeTowerBialgEquiv`; it does not
raise the file-wide or project-wide limit.  No broad-build or semantic-gate
claim is made here.

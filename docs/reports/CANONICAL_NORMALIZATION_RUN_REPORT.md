# Canonical generic normalization run report

## Result

The completed-local normalization architecture now uses the canonical rings

\[
K_C=\operatorname{Frac}(R)\otimes_R C,
\qquad
N_C=\operatorname{IntCl}_R(K_C).
\]

The implementation is in
`RequestProject/Conditional/CanonicalCompletedNormalization.lean` and is imported
by `RequestProject/Main.lean`.

The following declarations are proved:

- `CompletedGenericAlgebra`;
- `CanonicalCompletedNormalization`;
- `completedGenericAction` and `completedGenericAction_tmul`;
- `completedGeneric_isInvariant`;
- `canonicalNormalizationAut`;
- `canonicalNormalizationAction` and `canonicalNormalizationAction_coe`;
- `ExcellentGenericNormalizationPackage`;
- `integral_fraction_element_of_integral_image`;
- `canonicalNormalization_isInvariant`.

The obsolete arbitrary-algebra interface `CompletedNormalizationPackage` was
removed.  In particular, no package field asserts extension of automorphisms.
The extension is implemented by `AlgEquiv.mapIntegralClosure`.

## Fixed-ring argument

For a fixed element of `N_C`, compatibility of the canonical action with the
inclusion `N_C → K_C` makes its image fixed in `K_C`.  The proved Reynolds
base-change theorem supplies a fraction `y : FractionRing R` with that image.
The element is integral over `R`; injectivity of `FractionRing R → K_C` reflects
integrality to `y` by `IsIntegral.tower_bot`.  Finally,
`IsIntegrallyClosed.isIntegral_iff` places `y` in `R`.

The generic fixed-ring theorem explicitly assumes
`IsUnit (2 : FractionRing R)`.  This is the mathematically necessary tame
hypothesis: it does not follow from `IsDomain R` in characteristic two.

## Narrow external input

`ExcellentGenericNormalizationPackage` contains only:

- module-finiteness of `N_C` over `R`;
- normality of `N_C`;
- faithfulness of `N_C` over `R`;
- faithfulness of `K_C` over `FractionRing R`.

It contains no action, fixed-ring identity, transitivity, factor count,
quadratic data, parity, or étaleness.

## Public-library audit

### Present in the pinned Mathlib

`Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean` contains and
this development uses:

- `integralClosure` and `integralClosure.isIntegral`;
- `integralClosure_map_algEquiv`;
- `AlgHom.mapIntegralClosure` and `AlgHom.coe_mapIntegralClosure`;
- `AlgEquiv.mapIntegralClosure` and `AlgEquiv.coe_mapIntegralClosure`;
- `IsIntegral.tower_bot`.

`IsIntegrallyClosed.isIntegral_iff` is also present and used.  Thus canonical
automorphism restriction and the normalized fixed-ring proof require no
external theorem.

### Not present in this dependency checkout

No FLT package is included in the project dependencies, so the requested files
`FLT/HenselianLocalRing/Finite.lean` and
`FLT/HenselianLocalRing/EtaleDecomposition.lean` are not locally available to
import or audit.  Searches of the pinned Mathlib did not find a theorem named
`HenselianLocalRing.of_finite` or an equivalent finite-local-algebra
henselianity theorem in the required form.

The requested `Mathlib/RingTheory/Etale/Descent.lean` file is also absent from
this pinned Mathlib checkout, and no matching faithfully-flat étale-descent
declaration was found.  These facts remain candidates for a future backport;
none was reimplemented in this run.

### Remaining standard input

For the next factor stage, the still-standard missing input is construction of
a finite local-factor decomposition of the canonical normalization over the
henselian base (currently represented by
`HenselianFiniteAlgebraDecomposition`), together with finiteness/normality for
the canonical integral closure in the excellent geometric setting.  The
normalized fixed-ring identity itself is no longer packaged and is fully
proved.

## Verification

The full default build completed successfully with 8,081 jobs.  The new file
contains no `sorry`, `admit`, or suggestion tactics.  Kernel axiom inspection of
`canonicalNormalization_isInvariant` reports only `propext`,
`Classical.choice`, and `Quot.sound`.

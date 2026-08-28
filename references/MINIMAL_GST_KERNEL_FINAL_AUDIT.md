# Minimal GST kernel — final source-derived audit

## Frozen theorem

The preferred finite-level boundary is
`VasiuICM.Conditional.gst_preabelian_finiteLevel_sourceDerived` in
`RequestProject/Conditional/GSTFiniteLevelFromWittDensity.lean`.
It consumes primitive global data and `CanonicalWittLiftGeometry`; it does not
accept an assembled `WittLiftToCoverData`, raw completed system, terminal raw
comparison, supplied local étaleness, first-bad-stage datum, or horizontal
parity datum.

## Hypothesis classification

### 1. Primitive global finite-cover data

- The commutative rings/domains `V`, `A`, `B`, the DVR structure on `V`, and the
  algebra/scalar-tower maps `V → A → B`.
- The finite group `G`, its action on `B`, and compatibility with the `A`-action.
- `D : FiniteGaloisAlgebraData A B G`.  Its quotient data are not supplied
  separately: the geometry uses `D.toFiniteGroupQuotientData`.
- `T : TwoGroupTower B G`, the source global index-two tower.
- `π : V`, `hπirr : Irreducible π`, and the nonvanishing condition
  `hπ : algebraMap V A π ≠ 0`.
- `hTwoV : IsUnit (2 : V)`.  Oddness over `A` is derived by
  `isUnit_two_base`; no unit is reflected backward from a localization or
  completion.
- Finite presentation of `A → B` and noetherianity/domain assumptions on `A`
  are ambient standard hypotheses needed by the finite-cover argument.

### 2. Primitive canonical-lift geometry

- `hDense : GSTCanonicalLiftReductionsDense V A π`.
- `hGeometry`: for every Witt reduction point selected by density, a
  `CanonicalWittLiftGeometry D.toFiniteGroupQuotientData T π hπirr z Pdesc
  (isUnit_two_base hTwoV)`.
- Within each geometry object: the cover lift, completed local base, restriction
  of completed evaluation, positive-stage henselian decompositions, adjacent
  standard data, strict-henselian triviality, quadratic base data, localized
  invariant/product packages, and the uniformizer comparison.

### 3. Standard commutative algebra

- `Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage`, the narrow
  faithfully-flat formal-étale descent interface.
- The standard local, henselian, domain, UFD, localization, finite-product, and
  finite-étale packages appearing inside `CanonicalWittLiftGeometry`.
- `hGeneric : GenericallyEtaleAwayUniformizer V A B π`, the generic-open input
  for the finite cover.

These are separated from the Vasiu-specific construction: they express reusable
commutative-algebra mechanisms rather than the existence of canonical lifts or
of their selected geometric comparison.

### 4. Formally derived in the repository

From the preceding inputs, the preferred chain derives:

- the raw completed tower;
- the terminal raw comparison;
- the completed stage sections;
- adjacent actions/invariants/injectivity/finiteness;
- terminal raw étaleness away from the uniformizer;
- the first bad stage;
- horizontal parity;
- the quadratic contradiction;
- formal-étale descent;
- Galois propagation;
- special-fibre component construction.

It also derives the `A`-level oddness assumption from `hTwoV`, and derives the
finite quotient data from `D`.

### 5. Unresolved geometric comparison

- `hPurity : ZariskiNagataPurityConsequence V A B π` is the remaining global
  purity input.
- Inside each `CanonicalWittLiftGeometry`, `localBranchComparison` is the
  selected terminal branch comparison.  It is deliberately narrow: an algebra
  equivalence between the completed base change of the chosen local branch and
  the section-selected terminal factor.  No étaleness conclusion is stored.

## Remaining external or primitive inputs

The current boundary still treats the following as primitive/external:

- density of canonical/Witt reductions;
- the completed local-base construction;
- positive-stage henselian decompositions and factor normality/functoriality;
- strict-henselian finite-étale triviality;
- localized invariant and finite-product standard packages;
- the selected terminal branch comparison;
- Zariski–Nagata purity.

The first, the completed constructions, and the selected branch comparison are
Vasiu-specific geometry.  Strict-henselian triviality, localization/product
interfaces, descent, and purity are standard commutative-algebra or
algebraic-geometry interfaces (even where their present packaged APIs remain
project-local).

## Interface inefficiency

`CanonicalPositiveStageDecompositionData` currently includes redundant padded
stages after the terminal stage.  This is an interface inefficiency caused by
the uniform natural-number indexing of the raw system, not a mathematical gap.

## Import-cycle discipline

The preserved direction is:

`WittLiftToCover` → canonical-stage construction →
`CanonicalRawCompletedSystem` → `WittLiftToCoverAdapter` →
`CanonicalWittLiftGeometry` → `GSTFiniteLevelFromWittDensity`.

No canonical-stage module imports the adapter or geometry module.

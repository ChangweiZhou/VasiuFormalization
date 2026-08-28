# Represented component migration report

Date: 2026-08-15

## Implemented

`RequestProject/Conditional/AE3RepresentedComponentMigration.lean` constructs
the legacy `ComponentClosureData` package from the represented chartwise
π-contractions.  The local ambient, local closed subgroup, localized ambient
comparison, and generic-ideal equality are derived.  The construction accepts
only actual `PiContractedClosureData` evidence for each contracted ideal.

`toComponentClosureDataOfFlat` removes even that independent coideal premise:
from flatness of the actual `H₀'` coordinate algebra and flatness of every
contracted chart quotient, it invokes the π-closure theorem to derive the Hopf
coideal condition.

`RequestProject/Conditional/AE3RepresentedOverlapMigration.lean` constructs
the former `CommonAmbientData` boundary.  Both component restrictions are
identified with the same represented `GL_G.Index` over
`R/(I_i+I_j)` by the canonical `coordinateBaseChangeBialgEquiv`.

`RequestProject/Concrete/AffineGroupProperties.lean` defines actual flatness
and smoothness for represented affine groups as `Module.Flat` and
`Algebra.Smooth` of their coordinate algebras.  The global quotient-cover
descent package no longer accepts a caller-selected smoothness predicate.

## Focused verification

- `AE3RepresentedComponentMigration.lean`: exit 0.
- `AE3RepresentedOverlapMigration.lean`: exit 0.
- `AffineGroupProperties.lean`: exit 0.
- The focused downstream checks for `AffineAmalgamatedGroup.lean`,
  `AE3GlobalReductiveClosure.lean`, `AE3GlobalAmalgamation.lean`, and
  `TrivialAE3Model.lean` exit 0 after the smoothness retyping.

No repository-wide test suite was run.

## Remaining P2 boundary

The migration exposes the first substantive unresolved theorem rather than a
carrier defect: flatness of every contracted component quotient.  That result
depends on the source's fibre-reductivity/tangent-space argument.  Pinned
Mathlib still has no reductive group-scheme predicate.  Reduced-overlap
big-cell recovery, nilpotent-thickening uniqueness, affine-group effectivity,
reductivity descent, and strict-henselian descent also remain external.

Accordingly this milestone advances P2 but does not complete it.

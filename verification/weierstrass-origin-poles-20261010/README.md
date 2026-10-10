# Actual origin pole coordinates

## Original affine coordinates and strict origin pole bounds (2026-10-10)

The actual affine coordinate ring now maps to the punctured origin
neighbourhood D(d) intersected with D(u). This map is descended through the
original Weierstrass equation. It preserves the coefficient map and sends
the original x and y to d/u^2 and d/u^3. Its map to the original projective
cubic equals the original Y-chart map, by the already constructed homogeneous
Y/Z transition; no overlap compatibility is assumed.

Restriction from D(d) to its puncture is injective because u is regular.
The actual augmentation proves strict pole bounds: x has bound 2 and cannot
have bound 1, while y has bound 3 and cannot have bound 2 over a nontrivial
coefficient ring. More strongly, over every commutative coefficient ring,
a*x has bound 1 exactly when a=0 and a*y has bound 2 exactly when a=0.
These coefficient-sensitive statements include zero divisors and nilpotents.

A narrow adapter reuses Mathlib's existing monic-coordinate-ring basis to
prove the unique expression p(x)+q(x)y in the actual original affine quotient,
over arbitrary commutative coefficient rings. It does not rebuild that basis.
Four new proof sources and the focused endpoint harness passed with unchanged
limits and no proof-hole warning. All five endpoint axiom reports contain only
propext, Classical.choice and Quot.sound. Exact hashes, receipts and logs are
in verification/weierstrass-origin-poles-20261010.

The remaining overlap argument needs the full low-degree pole filtration
and its preservation under origin-preserving geometric isomorphisms; the
strict bounds for the two generators alone do not classify all affine
functions. Relative Weierstrass existence for arbitrary elliptic families,
independent canonical-model comparison, the prescribed full Hecke action,
CM reciprocity and healthy-regular full-limit EP remain separate obligations.
Finite quotients retain smooth finite-type geometry; full EP belongs to the
inverse limit. M1 and Target M are not complete.


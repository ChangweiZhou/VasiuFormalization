# Root one-parameter scheme API audit

This audit concerns the sentence in Proposition `prop:lie-recovery`, §3.2 that the integral truncated exponential realizes a root subgroup in `GL(M)`.

## Pinned APIs

- `Matrix n n R` is a ring for finite decidable `n`. `Matrix.toLinAlgEquiv'` is the stable algebra equivalence with `Module.End R (n → R)` and transports multiplication, powers, sums, and scalar multiplication.
- `Matrix.GeneralLinearGroup n R` is definitionally `(Matrix n n R)ˣ`. An element can therefore be constructed with a matrix, an explicit inverse, and the two multiplication identities. This avoids determinant-level choice.
- `Module.End` is the best reuse boundary for the existing `truncatedExp` additive and inverse laws.
- `LinearMap.toMatrixAlgEquiv` is available for integration with a caller-supplied finite basis; the verified matrix kernel itself uses the canonical basis of `n → R`.
- `MvPolynomial (n × n) R` and `Polynomial R` provide stable coordinate rings for matrix affine space and the affine line. `MvPolynomial.aeval` defines the pullback by specifying every matrix coordinate polynomial.
- `CommAlgCat` and affine-scheme functors are available, but constructing the represented `GL_n` natural transformation introduces substantial category and localization overhead unrelated to the algebraic kernel.
- `TensorProduct` remains appropriate at the root-`sl₂` scalar-extension boundary, but entrywise `Matrix.map` is simpler and more precise for arbitrary algebra-map naturality.

## Chosen representation

`Verified/RootMatrixOneParameter.lean` uses a small explicit functor-of-points structure. Its naturality law quantifies over every algebra homomorphism `A →ₐ[R] B`; it does not contain representability, injectivity, or closedness as data. This is preferable here to an actual `CommAlgCat` natural transformation because it keeps the verified algebraic statement independent of affine-scheme implementation details.

The coordinate-ring calculation is represented by the actual map

`MvPolynomial (n × n) R →ₐ[R] Polynomial R`.

Only the final translations

1. surjective coordinate-ring pullback implies represented closed immersion, and
2. closed immersion into matrix affine space plus factorization through the determinant open implies closed immersion into `GL_n`

are isolated as exact scheme-theoretic interfaces. Both are indexed by the concrete polynomial map/family rather than asserting the desired conclusion as unstructured input.

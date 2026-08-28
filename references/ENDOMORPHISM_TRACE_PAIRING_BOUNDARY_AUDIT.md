# Endomorphism trace pairing boundary audit

## Already proved at the start of this round

- A perfect restriction of an ambient pairing gives the orthogonal decomposition.
- The resulting projector and the `B`/`Bstar` operator identities are proved.

## Proved in this round

- The matrix pairing `(A,B) ↦ Matrix.trace (A * B)` is perfect over an arbitrary commutative ring, including an empty index type.
- The actual endomorphism pairing is defined by `X,Y ↦ LinearMap.trace R M (X.comp Y)`.
- For finite free `M`, this pairing is perfect.
- The pairing is symmetric.
- It agrees literally with the matrix pairing in every finite basis, using Mathlib's canonical trace; hence the final equivalence is basis-independent.
- The preferred source-facing restriction package uses this actual trace pairing and does not accept an arbitrary ambient equivalence.

## Still primitive source-specific input

- Perfectness of the restriction of the trace pairing to the actual integral Lie submodule `𝔤_R`.
- Construction and perfection of the actual Killing pairing.
- Identification of the supplied submodule with the integral Lie algebra arising from the group.
- Finite-projective/operator-to-mixed-tensor realization and action compatibility.
- Root-`sl₂` and schematic reductivity recovery.

## Important nonclaims

- A perfect ambient trace pairing does not imply that its restriction to an arbitrary submodule is perfect.
- The trace pairing is not the Killing pairing.
- None of these facts implies schematic reductivity.

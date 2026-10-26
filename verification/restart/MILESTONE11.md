# Rebuilt milestone 11: actual curve topology and parameter transcendence

Five newly rebuilt named modules passed focused Lean 4.28 fixed-cap checks; exact receipts and standard-three-axiom logs included. These are not recovered lost files.

- `NonunitParameterTranscendental`: a nonzero nonunit in a domain over a field, and its injective algebra-hom image, are transcendental. No residue separability assumption.
- `CurveClosedPoints`: derives closedness of every nongeneric point from an actual dimension-one affine cover.
- `SmoothCurveClosedPoints`: PRODUCES that cover from an integral smooth relative-dimension-one scheme over any field, using actual standard-smooth charts and the checked quasi-finite dimension theorem. No affine-cover/dimension/closedness premise remains in its final theorem.
- `CurveClosedSubsets`: proper closed subsets avoiding the generic point are finite, from noetherianity/sobriety and actual closed nongeneric points. Narrow finite-irreducible-decomposition donor attribution retained in the header.
- `CurveFiniteFibres`: a closed continuous map on such a curve has finite fibres if its generic image is not closed. This is a stated intermediate hypothesis, not an already-proved nonconstancy claim.

Next: prove actual transcendental P1 generic image is not closed and apply native proper-plus-quasi-finite finiteness to the SAME constructed parameter map. The original local parameter field-action compatibility remains to attach. No complete finite-map, trace/residue or Vasiu theorem asserted in this packet. No broad build/CI assertion.

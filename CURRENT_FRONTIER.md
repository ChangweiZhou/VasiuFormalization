# Current checked frontier — 2026-10-08

The full affine input-pair addition `affinePairSum`, with four chart restrictions, base compatibility and uniqueness, was published at `3ef3c71362fd91861ef9a076bb2720a6db143d78`. It assumes `[W.IsElliptic]` over an arbitrary commutative base and includes sums equal to infinity.

The next checked tranche constructs `inputInfinitySum` on the explicit D(E) neighborhood of an infinite first input and an affine second input. E specializes to one at O×Q and the sum specializes to Q. The actual Y×Z input tensor spectrum is covered by D(v) and D(E). The original projective cubic itself now has the genuine D(Y)/D(Z) input cover, with exact ranges of its existing chart inclusions. A generic diagonal-safe both-infinite addition formula is checked, but its actual scheme chart is still pending.

These five modules have 26 focused queries, all using subsets of the standard three axioms. See the [report](docs/INPUT_INFINITY_CHARTS_2026-10-08.md) and [exact endpoint/closure index](verification/input-infinity-charts-20261008/index.json). Actual mixed input overlaps and gluing, the opposite mixed input extension, the both-infinite neighborhood with coverage/comparison, full projective multiplication and group laws remain unfinished.

Intrinsic arbitrary prime-to-p torsion/full bases, compatible arbitrary-level cofinality and the actual all-level pre-abelian model producer remain open. The historical 3-power tower does not establish arbitrary prime-to-p cofinality. [The preceding frontier](docs/archive/CURRENT_FRONTIER_before_input_infinity_20261008.md) is preserved unchanged. No global audit or whole-repository build is claimed.

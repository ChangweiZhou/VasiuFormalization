# Current checked frontier — 2026-10-08

Actual affine addition is now commutative: `affinePairSwap_sum` identifies addition after the genuine tensor-factor swap with the original sum. The only base assumptions are `CommRing A` and `[W.IsElliptic]`. The comparison is proved on the actual chart covers using cleared projective cross minors; no density or desired compatibility is assumed.

The opposite addition domain, where the first input is affine, is checked alongside the prior domain where the second input is affine. Their genuine affine-square intersection is checked. The commutativity theorem supplies their missing compatibility; gluing their union is the next producer check. Reusable normalized-map comparisons and the both-infinite scalar overlap identities are also checked.

This tranche has 39 focused queries, all with exact closures contained in the standard three. See the [report](docs/AFFINE_SYMMETRY_2026-10-08.md) and [endpoint/log index](verification/affine-symmetry-20261008/index.json).

The genuine projective input cover and both-infinite chart/coverage remain accepted. Actual both-infinite overlap specialization, global addition gluing and group laws remain unfinished. Intrinsic arbitrary prime-to-p torsion/full bases, compatible arbitrary-level cofinality and the actual all-level pre-abelian producer remain open. The 3-power tower does not establish arbitrary prime-to-p cofinality. [Prior frontier](docs/archive/CURRENT_FRONTIER_before_affine_symmetry_20261008.md).

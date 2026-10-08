# Current checked frontier — 2026-10-08

Addition is now constructed on the entire affine input pair of an elliptic Weierstrass cubic over an arbitrary commutative coefficient ring. The morphism `VasiuICM.WeierstrassCubic.affinePairSum : Spec (SecantPairRing W) ⟶ projectiveScheme W` has the four literal chart formulas, base compatibility and uniqueness. The projective target includes sums equal to infinity.

The actual mixed overlaps have categorical intersection properties and proved map equalities. They glue the two Y/Z sums into `clearedAdditionSum`, and `clearedAdditionOpen_eq_affinePair` proves that its four-chart domain is the full affine-pair open under `[W.IsElliptic]`. The gluing itself has no ellipticity, domain or reducedness assumption. This tranche has 40 focused queries, all exactly `propext`, `Classical.choice` and `Quot.sound`. See the [construction report](docs/AFFINE_PAIR_ADDITION_2026-10-08.md) and [complete endpoint/log index](verification/affine-pair-addition-20261008/index.json).

Next are genuine input-infinity addition charts and their comparisons, including the neighborhood where both inputs are infinity, followed by full projective multiplication and group laws. Intrinsic arbitrary prime-to-p torsion/full bases, compatible arbitrary-level cofinality and the actual all-level pre-abelian model producer remain open. The historical 3-power tower does not establish arbitrary prime-to-p cofinality.

The [preceding frontier](docs/archive/CURRENT_FRONTIER_before_affine_addition_20261008.md) is preserved unchanged. Existing accepted results remain accepted. Failed attempts remain separate from successful checks; no whole-repository build or global audit is claimed.

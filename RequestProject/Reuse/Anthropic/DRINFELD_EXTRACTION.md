# Intrinsic Drinfeld basis extraction

Prepared 2026-10-09. This tranche generalizes the licensed Anthropic finite
representability proof to the existing `GoodReductionJacobian.RelativeGroupLaw`
interface and then applies the carrier-preserving adapter to the actual
`CommGroupSchemeOver`. It does not use the donor's projective scheme.

## Sources and licenses

Anthropic donor: `anthropics/fermats-last-theorem` commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, copyright 2026 Anthropic, PBC,
Apache-2.0. The adjacent `LICENSE` and `NOTICE` apply. Exact source files are
saved under `reuse/anthropic-6e837e7`, and the source/module mapping is in
`DRINFELD_SOURCE_MANIFEST.json`.

The donor's manifest pins Mathlib at
`db584cd6d46c92f209a44c0f1c829460d327499d`. Two rank compatibility slices are
needed because the project's Lean 4.28 dependency cache predates those files:

- `AnthropicRingFlatRank`: only the ring rank definition and pushout/bijective
  compatibility from `Mathlib/RingTheory/Flat/Rank.lean`, original blob
  `7d35764a596f6bccbb58315b4c82d0e99114bfe2`.
- `AnthropicSchemeFlatRank`: only the scheme rank definition, base-change
  compatibility, and rank of an isomorphism from
  `Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean`, original blob
  `1a9a0a36dcdeeb3212c29d25a11d1df2d3ce0ecf`.

These preserve Christian Merten's 2025 copyright and Apache-2.0 notice. Exact
Mathlib donor files are saved in `reuse/mathlib-db584cd`. The compatible proof
of ring rank under bijective change of base uses a common universe, sufficient
for every `CommRingCat` consumer here. The newer affine and restriction helper
APIs are provided separately by `AnthropicAffineCompat`.

## Bounded geometric dependency slice

The 1,114-line divisor-product proof needs invertibility only for its first
divisor. `AnthropicDivisorProduct` makes that an explicit `Fact` premise. In
`AnthropicGraphDivisor`, each induction step puts a section divisor first.
Its invertibility is produced by the standalone section-local-equation theorem
in `AnthropicSectionCartier`, using smooth relative dimension one. Thus the
product of graph ideals is finite, flat, locally finitely presented, and has
the expected degree.

The general divisor-removal theorem, general divisor invertibility theorem,
and faithfully-flat descent of Cartier ideals are deliberately not imported.
The two module-rank helper proofs remain necessary to establish finite
presentation in the product proof. The standalone finite-flat content/equalizer
producer is in `AnthropicFiniteFlatContent` and has its own extraction record.

## Construction and actual carrier

`AnthropicDrinfeldBasis` defines the donor's genuine divisor condition on any
existing relative group: the product of the graphs of all `n²` actual linear
combinations equals the base-changed ideal of its actual multiplication kernel.
`AnthropicDrinfeldBasisKernel` proves that a basis pair lies in that kernel.
`AnthropicDrinfeldBasisEqualizer` constructs the ideal cutting out the equality
condition. `AnthropicDrinfeldBasisRepresentation` takes the coordinate algebra
of that closed subscheme of the pair of torsion schemes and proves the unique
classification of basis pairs by algebra maps.

`Crystalline/IntrinsicDrinfeldBasisRepresentation` transfers the geometry
through the already checked equality of multiplication morphisms and identity
sections. It explicitly proves that the torsion ideal is the ideal of the
literal `torsionIncl`. The universal-curve consumer is
`Vasiu/StandardModularUniversalDrinfeldBasisRepresentation`.

The actual specialization requires only `CommRing R`, level `n ≥ 2`, and
invertibility of `n` in `CoordinateRing R`. Its geometric premises are supplied
by the checked finite-étale intrinsic torsion and relative-dimension-one
theorems. The theorem constructs a finite representing algebra. It makes no
claim yet about that algebra being flat, étale, or nonzero, existence of a basis
over a nonzero extension, identification with the
existing explicit level-three algebra, arbitrary compact-open quotients, or
completion of the full modular tower.

## Validation status

Source preparation is complete. The parent owns exclusive bounded compilation
and final publication. This note does not claim acceptance of uncompiled
modules. At the preparation boundary, `AnthropicFiniteFlatContent`,
`AnthropicAffineCompat`, and `AnthropicIdealSheafComapMul` had passed. The rank,
divisor, and representing-algebra modules were still being checked.

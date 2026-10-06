# Actual projective coefficient morphism: checked tranche

Base commit: `6896020c3d7a2d31a5155e8ea9c699334fcd5e8e`.

For arbitrary commutative rings A and B in a common universe, a Weierstrass curve W over A and a ring homomorphism f : A →+* B, this tranche constructs the actual morphism

`projectiveCoefficientMap W f : projectiveScheme (W.map f) ⟶ projectiveScheme W`.

The local maps are the coefficient maps on the actual degree-zero Y- and Z-localizations. They preserve the original base maps and each coordinate ratio, and commute with the actual affine quotient maps. The proved product-localization transition formula supplies their overlap compatibility. The proved Y/Z cover then supplies gluing. The resulting morphism has the prescribed chart restrictions and satisfies

`projectiveCoefficientMap W f ≫ structureMorphism W = structureMorphism (W.map f) ≫ Spec.map (CommRingCat.ofHom f)`.

There is no domain, discriminant, smoothness, supplied gluing map, or supplied square hypothesis. This removes the actual projective coefficient-morphism construction obligation. Its global cartesian universal property is still a separate obligation.

## Public endpoints

- `VasiuICM.WeierstrassCubic.zChartCoefficientMap`
- `VasiuICM.WeierstrassCubic.zChartCoefficientMap_mk`
- `VasiuICM.WeierstrassCubic.zChartCoefficientMap_base`
- `VasiuICM.WeierstrassCubic.zChartCoefficientMap_ratio`
- `VasiuICM.WeierstrassCubic.zChartCoefficientMap_toAffine`
- `VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap`
- `VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_mk`
- `VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_base`
- `VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_ratio`
- `VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_toAffine`
- `VasiuICM.WeierstrassCubic.projectiveCoefficientMap`
- `VasiuICM.WeierstrassCubic.zAwayι_projectiveCoefficientMap`
- `VasiuICM.WeierstrassCubic.zAwayι_projectiveCoefficientMap_assoc`
- `VasiuICM.WeierstrassCubic.yAwayι_projectiveCoefficientMap`
- `VasiuICM.WeierstrassCubic.yAwayι_projectiveCoefficientMap_assoc`
- `VasiuICM.WeierstrassCubic.projectiveCoefficientMap_over`
- `VasiuICM.WeierstrassCubic.projectiveCoefficientMap_over_assoc`

## Verification

Two new focused named modules passed, in three attempts. All seventeen named axiom closures are exactly `propext`, `Classical.choice`, and `Quot.sound`. Their genuine `.olean` and `.ilean` outputs are recorded with source, input and artifact hashes in the [focused index](../verification/projective-coefficient-morphism-20261006/INDEX.json); the [axiom log](../verification/projective-coefficient-morphism-20261006/axioms.log) preserves the checked output.

The first global-morphism attempt exited with one elaboration error: an extra final `rfl` followed a rewrite that had already closed the overlap goal. Its source, receipt and log are retained as rejected history. Removing that tactic changed no public statement, import, other proof text or query. It produced no accepted artifacts and is not counted as a passing check.

Each accepted check verified the pinned 9,980-module external runtime/source/artifact superset before and after Lean. The chart module reused ten historical project tuples and six accepted current producers; the global module reused twelve historical tuples and seven accepted current producers. The extra two historical tuples were restored by exact hashes, without recompilation. Both runs drained under their separately approved source-scoped controls. No whole-project build or CI acceptance is claimed.

## Remaining construction

The next obligations are the actual homogeneous-chart pushout transport, exact inverse images of Y/Z opens, and global cartesianness. Drafts of these subsequent results are excluded from this checked tranche. Geometric-fibre integrality and connectedness, relative group/multiplication/torsion/full-basis constructions, arbitrary prime-to-p levels and the actual all-level producer remain open. A pure 3-power level tower is not prime-to-p cofinal. The final pre-abelian integral model remains unfinished, and end-to-end work continues.

No CM-reciprocity detour, Va3-interface weakening, placeholder or caller-supplied conclusion is introduced.

## Preservation

Both accepted increments passed independent private archive readback, including every selected member, the inherited source/input/artifact chain and rejected history. The chart increment is 233,773 bytes (SHA-256 `f6300a278005e759a57b52d63a896cccc7cf46bbd124bfc41dd9942028770f96`); the global-morphism increment is 864,992 bytes (SHA-256 `c36c42edda8d8899b32a591f4d018244eababb920ef5b24e11ea3877da615230`). The latter verifies all eight current coefficient-producer tuples, twelve historical project tuples and the exact additional ten restored payloads. Immutable archive and receipt hashes are recorded in the focused index.

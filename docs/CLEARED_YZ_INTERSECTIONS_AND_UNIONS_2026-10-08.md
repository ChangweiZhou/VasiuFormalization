# Actual cleared Y/Z intersections and union addition maps

The checked construction now proves the categorical intersections of the actual cleared secant and tangent Y/Z opens and glues each pair's addition morphisms over its actual union. The coefficient ring and Weierstrass curve remain arbitrary.

## Checked endpoints

The principal geometric endpoints, in `VasiuICM.WeierstrassCubic`, are:

- `clearedSecantYZOverlap_isPullback`
- `clearedTangentYZOverlap_isPullback`
- `clearedSecantYZUnionSum`
- `clearedTangentYZUnionSum`

The five new modules have 3 + 3 + 4 + 7 + 10 = 27 actual axiom queries. Every closure is exactly `propext`, `Classical.choice`, and `Quot.sound`. The [verification index](../verification/cleared-yz-intersections-unions-20261008/index.json) lists every queried name, source hash and actual log. There was no whole-repository build or global audit.

The two ring pushouts use the actual named restriction maps. Four base-map equations are proved for those maps. Applying Spec gives affine pullbacks, and composing with the common open immersion gives their intersection universal properties in the original cubic's relative square. The two-open cover is constructed on the union of the images. Its gluing proof transports the already established overlap equality through the actual pullback; it proves literal restrictions, uniqueness and compatibility with the structure morphism.

## What this removes

The actual Y/Z intersection universal-property obligation is discharged for both secant and tangent charts. Each corresponding addition map is now constructed on its Y/Z union, with no supplied compatibility axiom or assumption that the union covers the ambient square.

The supporting import change replaces one wholesale Mathlib import with the needed modules. Existing declaration and proof bodies in those import-only changes are preserved. Agreement receives public bridges to its already checked abstract localization lemmas and one abstract-coordinate pushout bridge. Those constants avoid expanding concrete coordinate formulas in the actual specialization. Earlier stopped versions remain unaccepted; the successful versions and actual logs are identified here.

Old inline axiom-print commands were omitted from local dependency rebuild copies. Only Agreement is included here with those obsolete inline queries removed; their accepted results remain in the earlier published verification records. The new modules keep their actual focused queries. Missing dependency oleans were rebuilt only because these new modules import them.

There are two existing unused-simp warnings in the Agreement build and one unused-section-variable warning in the generic gluing module. They did not prevent compilation.

## Remaining construction

The two Y/Z unions have not yet been glued to each other. Cross-pair compatibility and the resulting larger union are next. Complementary and input-infinity coverage, global multiplication and group laws remain open. No union here is asserted to cover the full relative square, and the cleared triples may vanish outside the specified opens.

Intrinsic prime-to-p torsion and full bases, arbitrary-level compatibility/cofinality, the actual all-level producer and the final pre-abelian integral-model construction remain unfinished. The historical 3-power tower does not establish arbitrary prime-to-p cofinality.

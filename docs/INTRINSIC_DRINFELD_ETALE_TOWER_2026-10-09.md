# Finite étale intrinsic full-level moduli and the original tower

For the original universal elliptic curve, every represented invertible level n ≥ 2 is now finite étale and flat over its original coefficient base. The previously chosen moduli packages are retained. Every actual level-forgetting transition is also finite étale and flat.

## Geometric construction

The literal intrinsic torsion kernel is finite étale at an invertible level. Its pair scheme carries the universal two sections, and its pulled-back kernel carries their n² actual group-law combinations. Each section has clopen image. The union of the uncovered points and the overlaps of distinct sections is clopen; its image under the finite étale kernel structure map is clopen. The complement is the constructed basis locus.

The base-change proof uses the actual cartesian section square and existence of points over compatible pairs. It never assumes that the two projections of a general scheme pullback are injective on points. The resulting open commutes with arbitrary base change, and its range criterion is precisely disjoint coverage by the literal base-changed sections.

The already constructed basis ideal has zero pullback exactly when the original intrinsic graph-product ideal equality holds. The new actual-kernel comparison equates this with that disjoint-cover condition on every test scheme. Hence its literal closed subscheme is isomorphic, over the original pair scheme, to the constructed clopen locus. Its inclusion is both closed and open, so its structure map is finite étale.

## Original representing packages and tower

The licensed affine representability argument is reused on this exact basis scheme to construct a finite étale representing algebra and universal pair. The existing uniqueness equivalence of moduli packages transfers algebraic étaleness to every package of the same genuine functor, including the previously chosen universal tower packages. The level maps remain the original section-scaling maps. Their étaleness follows from their compatibility with the étale structure morphisms; their finiteness was already proved.

Main endpoints:

- `CommGroupSchemeOver.intrinsicBasisSchemeIsoLocus`
- `CommGroupSchemeOver.intrinsicBasisScheme_etale`
- `CommGroupSchemeOver.exists_finiteEtale_represents_isDrinfeldBasisOver`
- `CommGroupSchemeOver.drinfeldLevelModuliPackage_etale`
- `StandardModularUniversalProjectiveCurve.universalDrinfeldPackage_etale`
- `StandardModularUniversalProjectiveCurve.universalDrinfeldTower_struct_etale`
- `StandardModularUniversalProjectiveCurve.universalDrinfeldTower_transition_etale`

## Exact scope

The generic construction assumes a separated smooth relative-dimension-one commutative group scheme over an affine base and finite étale intrinsic n-torsion. The universal-curve specialization supplies those hypotheses when n is invertible. The algebra/package construction uses n ≥ 2. No rank, splitting, representability, nonemptiness, or arbitrary flatness premise is substituted for the proved geometric conditions.

This does not yet prove nonemptiness or surjectivity of every level scheme or transition, general constant torsion rank, pairings, nonunit torsion, or healthy-regular extension. The earlier inverse-limit universal property remains available, with its explicit nonempty level-index assumption for base-map compatibility.

## Verification and provenance

Eleven new producer files passed Lean 4.28.0 using the ordinary one-job, 6500 MB, 180-second-per-file checker. Exact source hashes and successful producer logs are in `verification/intrinsic-drinfeld-etale-20261009/`. Accepted dependencies were reused. The affine representation proof retains the Apache-2.0 Anthropic copyright and pinned upstream attribution to `anthropics/fermats-last-theorem` commit `6e837e75355538c7f80bab5b956861e86c4eacc2`; existing LICENSE and NOTICE files remain authoritative.

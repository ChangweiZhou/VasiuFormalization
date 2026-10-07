# Actual categorical tangent/secant intersection

Checked on 2026-10-07 with Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

For every commutative ring `A` and Weierstrass curve `W` over `A`, the already constructed product-localization chart is now proved to be the categorical intersection of the actual secant and tangent-neighborhood open immersions into the existing relative cubic square.

## Construction

Let `C` be the accepted affine-pair ring, `x = secantDifference W`, and `D = tangentDenominator W`. The actual restriction maps from `C[1/x]` and `C[1/D]` into `C[1/(x*D)]` form a categorical pushout in `CommRingCat`.

The generic private proof constructs the universal ring map by `IsLocalization.Away.lift`. Cocone compatibility makes the images of both denominators units, hence their product a unit. Localization extensionality proves both factorizations and uniqueness. The universal property is proved rather than supplied as an assumption.

Applying `Spec` yields the pullback over `Spec C`. Composing the common actual affine-square open immersion transports that pullback into `E ×_Spec(A) E`, using its monomorphism property. Existing source files, map definitions and public statements are retained.

## Exact public endpoints

All three names have the prefix `VasiuICM.WeierstrassCubic.`.

- `tangentSecantOverlap_isPushout`: the actual localization-ring restriction square is a categorical pushout.
- `tangentSecantOverlap_isPullback_affine`: the accepted overlap and its actual projections form the pullback over the affine-pair spectrum.
- `tangentSecantOverlap_isPullback`: exactly
  `IsPullback (tangentSecantOverlapToSecant W) (tangentSecantOverlapToTangent W) (secantOpenInclusion W) (tangentNeighborhoodOpenInclusion W)`.

Only `CommRing A` and `WeierstrassCurve A` are required. No field, domain, discriminant, smoothness, coverage, or group-law hypothesis is added.

## Focused verification and provenance

One new named module was accepted, with three `#print axioms` queries. All three closures are exactly `propext`, `Classical.choice`, and `Quot.sound`. The exact log and source/input/artifact hashes are in [the verification index](../verification/tangent-intersection-20261007/index.json).

The actual project dependency cone is six modules: four historical modules and the accepted Secant and TangentNeighborhood producers. The checked superset is fifteen modules, with nine explicitly unused historical modules. Those reused tuples are not new proof checks. Both exact input brackets cover the qualified 9,980-module external superset. No whole-repository build was run.

The successful run exited 0 and strictly drained at `2026-10-07T06:03:24.729300+00:00`, after 109.517018926 seconds, with sampled peak RSS 3,248,021,504 bytes. The ordinary 4.5 GiB RSS / 180-second profile was unchanged. Genuine named `.olean` and `.ilean` artifacts were emitted.

Two earlier attempts failed at the same localization instance boundary and remain preserved separately. A goal type annotation did not control the implicit carrier inferred by the extensionality theorem. The accepted repair supplies `S := Localization.Away (x*y)` explicitly. Public statements, imports, hypotheses, query count, heartbeat settings and resource bounds were unchanged. All error-recovery `sorryAx` output from rejected runs is excluded from acceptance.

Source SHA-256: `1033a3a200523d2e803c6810a490ffb8af8f5f53cd538cc38e91f8b37967063d`.
Accepted receipt SHA-256: `7bd7d28a7ca7a7dfc940029d80b42a8f94bacc0d2d4a65edfa04106eecaa908d`.

## Obligation removed and remaining work

The explicit common chart previously had restriction morphisms and a checked equality of the two addition maps. Its universal intersection property is now proved for those actual maps, removing the missing categorical premise needed to glue them.

The next construction is an actual partial addition morphism on the defined union of the two chart images, with literal restrictions, an over-base identity, exact union image and uniqueness. This tranche does not yet construct that glued morphism. Complementary vertical and infinity coverage, full multiplication, and global group laws remain open.

Arbitrary prime-to-p torsion/full bases, their compatibility, the actual all-level producer, and the requested end-to-end pre-abelian integral model are unfinished. The earlier 3-power tower does not establish arbitrary prime-to-p cofinality.

## Preservation

The exact independently verified private checkpoint and predecessor chain are recorded in the verification index. The preceding checked TangentNeighborhood publication is commit `2037d416de59c8f1189f94e9ca7eea1e62590db2`. Historical frontier and task-state text remain under `docs/archive/`.

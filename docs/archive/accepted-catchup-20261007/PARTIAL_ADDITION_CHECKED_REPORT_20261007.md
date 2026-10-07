# Checked partial addition on the secant/tangent union

This tranche constructs an actual morphism from the defined secant/tangent open union in the original Weierstrass cubic's relative square to that same cubic, over an arbitrary commutative coefficient ring. Its restrictions are literally the two previously checked sum morphisms. The construction is over the original base and is unique with those two restrictions.

The open domain is exactly the union of the images of `secantOpenInclusion` and `tangentNeighborhoodOpenInclusion`. The proof builds a cover from the original chart schemes. Compatibility is derived using the checked categorical intersection and its universal lift, then the scheme gluing theorem constructs the morphism. No caller supplies a coverage or gluing conclusion.

## Verification

- New checked module: `RequestProject.Vasiu.WeierstrassCubicPartialAddition`.
- Source SHA256: `a3c10bdbaa9a218a27ac39a7b27700eb4cd592c7a1836b9dd06330e9c349b936`.
- Accepted focused receipt SHA256: `6cb41c85fbf45f2ea1d6d999226d25914a4c4e950fd457e2ec3a90c2746ded4e`.
- Strict successful terminal: 2026-10-07 06:55:32.228773 UTC; exit zero, no errors, owned processes drained.
- One new module accepted after one rejected elaboration attempt. The rejection, original source and both historically unchecked rescue versions remain preserved separately.
- All 21 named axiom queries return exactly `propext`, `Classical.choice`, and `Quot.sound`.
- Actual project import closure: seven modules, comprising four historical modules and Secant, TangentNeighborhood and TangentSecantIntersection. The verification also retained the explicitly recorded conservative set of sixteen project tuples; its nine unused historical tuples are not claimed as proof dependencies.
- The exact pinned Lean 4.28.0 / Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` runtime and import inputs were verified before and after the focused check. No whole-repository build was run.
- Genuine output SHA256 values: `.olean` `5c05ee780d0b5c91eacd6735c178d14f796da8ed1bfa8eba84c130c34fcbd362`; `.ilean` `887bafeec53bffabacf30dc9434dd34a8e7b52529bc2b5c9db2b62d7a5ed4922`.

## Named endpoints

Every name below has prefix `VasiuICM.WeierstrassCubic.`. Sixteen explicit declarations and five generated reassociation companions were queried:

1. `secantTangentUnion`
2. `secantTangentUnionScheme`
3. `secantTangentUnionInclusion`
4. `secantTangentUnionInclusion_isOpenImmersion`
5. `secantTangentUnionInclusion_range`
6. `secantToUnion`
7. `tangentNeighborhoodToUnion`
8. `secantToUnion_open`
9. `secantToUnion_open_assoc`
10. `tangentNeighborhoodToUnion_open`
11. `tangentNeighborhoodToUnion_open_assoc`
12. `secantToUnion_isOpenImmersion`
13. `tangentNeighborhoodToUnion_isOpenImmersion`
14. `secantTangentSum`
15. `secantToUnion_sum`
16. `secantToUnion_sum_assoc`
17. `tangentNeighborhoodToUnion_sum`
18. `tangentNeighborhoodToUnion_sum_assoc`
19. `secantTangentSum_over`
20. `secantTangentSum_over_assoc`
21. `secantTangentSum_unique`

## Preservation and publication state

Private Library checkpoint `libfile_0a219f45fe1c81919283f1f1b33c0983`, version 0, contains the accepted source/artifacts and successful evidence alongside the rejected history. Its archive is 696,107 bytes, SHA256 `00d9363c19eaff86a19394696738ec1d0347ddaa29d66d1133652fa7e42cdc86`; manifest SHA256 `de268dc800ee6c095769becc8f6538b05b72fb4522421d998698d4670cb9ca7c`.

An independent Library readback and fresh restore passed at 07:23:42.597281 UTC. Readback receipt SHA256: `13bae619f06f0ce44b90f6770a1b96fa8ae3b4b928e2f742afc61f9d6a516382`. It verified 119 newly selected files, 1,205 inherited files, seventeen prior layers and eighteen catalogued accepted tuples. The twenty-nine historical extra artifacts were retained without promotion. A preceding verifier invocation rejected a relative input path before hashing or extraction; the unchanged verifier passed with the exact absolute readback path, and that invocation history is retained separately.

This report is local and is not a new Git checkpoint. The last verified published head remains `2037d416de59c8f1189f94e9ca7eea1e62590db2`. Publication of the preceding Intersection verification index is paused following the authorization review; this tranche does not bypass that pending decision.

## Remaining mathematical work

The defined union has not been proved to cover the full relative square. Complementary vertical and infinity neighborhoods, their actual maps and overlap compatibility, total coverage under the required smoothness hypotheses, and the global group laws remain to be constructed. The next narrow prerequisite is the homogeneous equation for denominator-cleared secant/tangent triples over arbitrary coefficient rings; a triple satisfying that equation alone need not define a projective point.

Torsion, full level structures at arbitrary prime-to-p levels, arbitrary-level cofinality and the actual all-level producer for the requested pre-abelian integral model remain open. The earlier checked three-power tower does not establish arbitrary prime-to-p cofinality.

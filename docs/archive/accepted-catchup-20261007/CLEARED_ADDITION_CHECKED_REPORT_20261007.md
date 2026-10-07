# Checked denominator-cleared addition equations

The actual secant and tangent triples now satisfy the actual homogeneous Weierstrass cubic over an arbitrary commutative coefficient ring. The proofs use the intrinsic first affine-point equation and the already checked divided-difference identity, with a polynomial identity over a general commutative ring. No denominator is cancelled.

Writing d for the chosen denominator and q for the slope numerator, put r = q² + a₁qd − (a₂ + x₁ + x₂)d² and v = −(q + a₁d)r + (qx₁ − dy₁ − a₃d)d². The cleared triple is (dr, v, d³). The secant specialization uses d = x₁ − x₂ and q = y₁ − y₂; the tangent specialization uses the previously constructed D and N.

These triples can vanish. This tranche proves homogeneous equation identities; it does not by itself construct projective points or scheme morphisms. Localizing at a coordinate that becomes a unit is the next step.

## Focused verification

- Module: `RequestProject.Vasiu.WeierstrassCubicClearedAddition`.
- Source SHA256: `b3a9a99314224b1ab96f73d57b5d1a00e8f0836861074d5ea31d10e27b8576a3`.
- One new module accepted on its first focused attempt; no rejected ClearedAddition proof attempt.
- Accepted receipt SHA256: `9bf8b15ec3fe7b3d055f6546283b498283c7356674c4788bdbd300fdc827b07d`.
- Successful strict terminal: 2026-10-07 07:49:56.592616 UTC, exit zero, no errors, all owned processes drained.
- All five named axiom queries return exactly `propext`, `Classical.choice`, and `Quot.sound`.
- Actual project dependency cone: four historical modules plus Secant and TangentNeighborhood, six total. The retained checked superset has thirteen historical tuples plus those two accepted producers, fifteen total. The nine additional historical tuples are extra checked inputs, not mathematical dependencies. PartialAddition is a private-preservation workflow barrier, not an import dependency.
- The pinned Lean 4.28.0 / Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` inputs were verified before and after the focused check. No whole-repository build was run.
- Genuine `.olean`: 1,851,144 bytes, SHA256 `d9cc5c8fce0841a5fbc0b8bec8220665d116811a24902e85f384cfa36abf49fb`.
- Genuine `.ilean`: 34,168 bytes, SHA256 `3c524bde161b5f255ff0e00c7691d706cf66fe53b6f9f523e22f4ad525f531a2`.

## Exact endpoints

Each has prefix `VasiuICM.WeierstrassCubic.`:

1. `clearedAdditionCoordinates`
2. `clearedSecantCoordinates`
3. `clearedTangentCoordinates`
4. `clearedSecantCoordinates_equation`
5. `clearedTangentCoordinates_equation`

The two equation statements require only `{A : Type u} [CommRing A] (W : WeierstrassCurve A)`. Their conclusions are `(W.map (algebraMap A (SecantPairRing W))).toProjective.Equation` applied to the actual respective triple. No field, domain, reducedness, characteristic, smoothness or nonvanishing assumption is added.

## Private preservation and publication

The accepted checkpoint is Library `libfile_3a1c6568b4fc81919448e725d4bdb596`, version 0. Its archive is 990,807 bytes, SHA256 `b71dd981309c85fad5107d3e3003c14df57ff176c3fb12df1976c8c849edc2f6`; manifest SHA256 `598f1ba1015adda8aecf6981db1f5d643947945eb4de93e48f0f75c1434517f4`.

Independent Library readback and fresh restore passed at 08:02:20.988467 UTC. Readback receipt SHA256: `ec7e5f6e64e7182d46e7943e57c813a339b2be78e8d20d655038525f816e1cba`. It verifies 62 new files, 1,324 inherited files, eighteen prior layers and nineteen accepted tuples, retaining twenty-nine historical extra artifacts without promotion. Earlier rejected history and the historical unchecked source rescue remain distinct.

This report is local. The last verified published Git head remains `2037d416de59c8f1189f94e9ca7eea1e62590db2`; the preceding Intersection index is paused pending the user's explicit publication decision. This tranche does not bypass that pause.

## Next construction and remaining scope

The next authorized source step localizes at each cleared Y numerator, descends U = X/Y and V = Z/Y through the existing Y-chart quotient, and uses the accepted Y-chart isomorphism to construct two actual morphisms into the original cubic, with source open immersions and over-base identities.

Complementary-chart agreement and coverage, input-infinity neighborhoods, global multiplication and group laws remain open. Torsion, full bases at arbitrary prime-to-p levels, arbitrary-level cofinality and the actual all-level pre-abelian integral-model producer remain open. The earlier three-power tower does not establish arbitrary prime-to-p cofinality.

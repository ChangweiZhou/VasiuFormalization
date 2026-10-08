# Four-chart affine coverage under ellipticity

For an arbitrary commutative coefficient ring and a Weierstrass curve with invertible discriminant, the actual secant difference, tangent denominator, cleared secant Y coordinate and cleared tangent Y coordinate generate the unit ideal. Their principal opens therefore cover `Spec (SecantPairRing W)`, and the module constructs the corresponding four-member scheme open cover.

The proof passes to a maximal-ideal quotient only inside a contradiction. If all four generators vanished there, the two input points would coincide and both partial derivatives would vanish at a point on the mapped elliptic curve. This contradicts nonsingularity. No nontriviality, domain or reducedness assumption is imposed on the original base ring; the zero-ring case is included.

The producer and all eight focused queries passed, with exactly `propext`, `Classical.choice`, and `Quot.sound`. The actual source, audit and logs are recorded alongside `index.json`.

This is coverage of the affine-pair spectrum. It does not cover pairs with an input at infinity, construct a global group law, or complete the all-level pre-abelian model. The geometric identification with the larger-union addition domain remains a separate check.

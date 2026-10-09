# Intrinsic torsion on the constructed elliptic group scheme

The actual commutative group scheme now supplies multiplication by every natural number n and its intrinsic kernel as an actual fibre product with the origin. `projectiveTorsionScheme` is the resulting commutative group scheme; its carrier is literally the pullback of `projectiveMultiplicationBy` and the original origin section. Its inclusion in the original projective cubic is a closed immersion and satisfies the defining multiplication equation.

This reuses the existing GroupSchemeOver, MultiplicationByN, KernelGroupObject and TorsionScheme machinery. It does not replace the original cubic with a split coordinate algebra, and does not assume or claim torsion finiteness, finite-flat rank or a full level basis.

The completed source check and five standard-axiom queries from session19685 are retained in the [index](../verification/intrinsic-torsion-20261008/index.json). They were not repeated for this checkpoint.

Next is equality of the old explicit degree-nine tripling morphism with intrinsic multiplication-by3. The existing G1/G2/G3 tangent-then-secant identities and existing explicit zero-fibre isomorphism are being reused. A selective licensed Anthropic EDS/division-polynomial torsion port proceeds independently. The actual full-level moduli/tower and required extension-property clauses remain open.

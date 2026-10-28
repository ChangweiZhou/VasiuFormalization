# M127 — Literal structural constants after arbitrary affine base change

If S is affine noetherian and g:T→S is ANY map from an affine T, then the literal original basechanged structure map (A.baseChange g).hom.appTop is bijective. T need not be noetherian, reduced, or flat over S.

The produced finite affine cover and actual unit tensor charts compare the two Čech differentials. Universal source coefficient exactness produces each target cycle from a literal coefficient times the source unit vector. Native target kernel gluing, the pullback-unit isomorphism, and its exact local pure-tensor readback identify that cycle with the actual structural pullback of a function on T. The original identity section proves injectivity.

AbelianSchemeNoetherianUniversalBaseConstantsV2 passed the fixed Lean 4.28.0 check in 26.89 seconds. Its printed endpoint axiom set contains only propext, Classical.choice, Quot.sound. The promoted source is byte-identical to the successful immutable candidate.

This is a genuine arbitrary-basechange statement for structural global functions, not positive identity-divisor H0. It does not assert that every abelian family over an arbitrary base descends to a noetherian source. No finite local freeness or arbitrary positive-divisor H0 comparison is claimed. Publication remains pending approval; no remote commit is claimed.

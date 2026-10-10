# Actual origin pole filtration

## Actual low-pole filtration on the original affine curve (2026-10-10)

For every commutative coefficient ring, an original affine function has pole
bound 2 at the actual origin exactly when it is a+b*x. It has bound 3 exactly
when it is a+b*x+c*y. The proof uses the actual quotient normal form and clears
x^i*y^j at exponent 2*i+3*j. For finite sums with distinct weights, evaluation
of the cleared highest numerator at the original origin recovers precisely
its base coefficient. Thus the result retains nilpotents and zero divisors;
no field, domain, reducedness, valuation or assumed coordinate change enters.

The same filtration remains valid after shrinking by any extra denominator
whose actual origin augmentation is a unit. For every original affine function
and every bound n, the near-origin clearing predicate is equivalent to the
fixed D(d) predicate. The corresponding localizations are also constructed as
actual open subschemes of the original projective cubic, with explicit
factorizations of the original zero section through each one.

Seven new proof files and the focused endpoint harness passed under the
unchanged default limits, with no proof-hole warning. All five endpoint axiom
reports contain only propext, Classical.choice and Quot.sound. Exact accepted
hashes, per-file receipts and logs are in
verification/weierstrass-origin-filtration-20261010. Previously checked origin
coordinates and the existing Mathlib monic basis are reused unchanged.

The remaining overlap step is geometric: derive preservation of this pole
filtration for the actual affine restriction of an origin-preserving projective
isomorphism, then recover its admissible Weierstrass coefficients. Pole
preservation is not assumed or reported as proved by this tranche. Existence
of relative Weierstrass presentations for arbitrary elliptic families remains
separate, as do independent canonical-model comparison, the prescribed full
Hecke action, CM reciprocity and healthy-regular full-limit EP. Finite quotients
retain smooth finite-type geometry; full EP belongs to the inverse limit.
M1 and Target M are not complete.


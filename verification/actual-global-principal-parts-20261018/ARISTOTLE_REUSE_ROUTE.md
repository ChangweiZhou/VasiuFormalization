> Historical focused-check report; see README.md for the final publication scope and current gap boundary.

# Restricted Aristotle reuse and next geometric obstruction

Source heads:
- VasiuFormalization: 60e6ff9e644d32529238742c2de31882fdb11022
- arithmetic-cohomology/Aristotle: 44a7eceaa2472c1354f4e0e886afa0944a514603

The read-only audit found real but restricted genus-zero inputs:
RequestProject/Geometry/P1Residue.lean proves resPairC_eq_residue for a finite
LaurentPolynomial, using the coefficient at -1 of Polynomial.toLaurent p * eta.
It also proves explicit P1 Cech Serre duality. The related
PNSerreDuality/P1TopResidue.lean supplies an explicit cochain contraction.
These are not LaurentSeries/HahnSeries local residues or a sum over places.
Their inherited source-matched successful receipts are historical evidence,
not fresh checks of the current complete dependency closure.

To reuse these results, first identify the actual rational differential on
P1 with the explicit finite-support/cochain model and its residue coefficient.
A LaurentPolynomial-to-LaurentSeries coefficient bridge alone does not prove
reciprocity for an arbitrary elliptic curve.

## Noncircular candidate reduction

For an arbitrary field K and A : AbelianSchemeCore(Spec K) of smooth relative
dimension one, the existing AbelianIdentityStalkAlignedParameter supplies a
regular identity-chart parameter t; AbelianIdentityStalkDVR proves the actual
identity stalk is a DVR. These do not by themselves identify the whole
carrier as an integral normal curve or produce a global finite map.

A prospective route, with the following genuinely missing proofs, is:
1. Construct the global integral/normal-curve/function-field interfaces.
2. Extend t to a separating finite morphism A -> P1, etale at the rational
   identity point. This route uses the existing parameter rather than an
   unproved Weierstrass presentation or Riemann--Roch rank formula.
3. Glue each original positive-divisor section times the actual invariant
   differential to a rational differential, regular away from the identity;
   identify its local expansion with the existing weighted Taylor expression.
4. Define the differential trace for the finite separable function-field
   extension and prove preservation of regularity plus the required local
   residue identity. Ring-element trace/localization is insufficient; wild
   ramification and inseparable residue fields need proper treatment.
5. The differential trace then has only a possible pole at 0 on P1. A proved
   comparison with the Aristotle P1 model can support the one-pole residue
   calculation. This narrower route avoids constructing residues at every
   closed point of A, but does not remove the trace theorem.

## Existing Vasiu candidates do not close step 2

P1SourceBaseRegression is a migration-checkpoint name, not projective line.
StandardModularWeierstrassFibre is an analytic complex-period result.
StandardModularUniversalMultiplicationFinite constructs finite A -> A
multiplication and finite torsion over the base, not A -> P1.
WeierstrassCubicAffinePolynomialPair gives p(x)+q(x)y normal forms and
WeierstrassCubicOriginPoleCoordinates gives x=d/U^2, y=d/U^3 for an already
supplied WeierstrassCurve. They can support a model-specific affine projection
but using that model to obtain the missing arbitrary-core presentation would
be circular. This was a focused source inspection, not exhaustive absence.

No new global-residue machinery or assumptions were introduced in this work.

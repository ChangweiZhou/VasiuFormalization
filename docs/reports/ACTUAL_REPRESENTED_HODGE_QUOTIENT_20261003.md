# Actual represented Hodge orbit and exact-level quotient

This round proves that the existing cover Hodge domain is equivariantly equivalent to the actual represented conjugacy orbit of the exact target Hodge morphism in GL2 × Gm. It constructs that orbit and its rational action, then carries the proved complex-point quotient comparison to this concrete domain at the unchanged enlarged subgroup. It does not identify an independently supplied CanonicalModelComplexIndex.hodgeDomain, prove a canonical scheme isomorphism, or close the integral-model output.

## Proved constructions

- AffineGroupRealConjugation constructs conjugation as an actual coordinate-algebra morphism and proves the Hopf laws from universal points. Its point formula holds on every commutative real algebra.
- StandardModularHodgeConjugacyDetermination proves the exact fixed h has matrix aI + b h(i). Within this fixed conjugacy orbit, equality at i determines the full represented morphism. This is not an assertion about arbitrary Deligne-torus morphisms.
- StandardModularTargetHodgeOrbit constructs a Type-0 subtype of actual represented conjugates of the exact GL2 × Gm target h. The toric component of that h is proved fixed and trivial. Projected evaluation at i gives an equivalence with the existing cover domain and intertwines actual real conjugation.
- StandardModularTargetHodgeRationalAction constructs scalar extension of actual rational target points through the checked base-change coordinate equivalence. The cover-projection square and rational equivariance are proved. representedHodgeDomain uses this actual orbit and action.
- StandardModularRepresentedHodgeQuotient identifies the two adelic relations at each exact finite-adelic level. The resulting quotient equivalence commutes with level transitions and right translation to the forced conjugate level. At correctedCompactOpen, for prime p ≥ 5, it gives the complex-point equivalence with the actual fixed algebra. Its projection formula is the existing D-to-S marked classifier followed by the actual invariant inclusion.

## Verification

All five new sources passed focused Lean 4.28.0 checks. Their seventeen printed closures contain only propext, Classical.choice, and Quot.sound; the accepted logs have no warnings. The unchanged ModularCurveToricTargetHodgeCompatibility prerequisite also passed. Matching source, recursive project-input and artifact hashes are preserved in the focused evidence. Failed development attempts are excluded from accepted evidence. No full repository build or CI run is claimed.

## Remaining integration boundary

The mathematical comparison with the exact represented target h-orbit is now proved. The existing CanonicalModelComplexIndex stores its Hodge domain independently, so an arbitrary instance is not identified by these theorems. The current actualModularBoundary also erases its level argument and returns the old product-level generic object; it has not been changed to the enlarged-level fixed-algebra scheme.

The new result is a complex-point equivalence with an exact projection formula. Canonical scheme identification, transport to the actual reflex-prime generic base, algebraic canonicity, general-base moduli representability, and final source-faithful integral output remain open. Live legacy smoothness/action/finite-quotient-extension-property consumers are unaffected. Legacy reductivity interfaces are not upgraded to genuine reductivity. No source-input count, carrier/output gate, S2, K-CERT, final O, M1, or Target M closure is claimed.

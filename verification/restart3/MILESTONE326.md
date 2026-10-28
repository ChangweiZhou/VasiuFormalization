# M326 — Original geometric thickening kernel model and exact quotient interfaces

For the literal coefficient thickening X_n of the ORIGINAL closed projective
subscheme, its actual closed composite into polynomial Proj defines K_n.
Native scheme-theoretic image produces X_n ≅ K_n.subscheme, with exact
original projection and tower-transition readbacks. I≤K_n and the tower
ideal inequalities are proved. No supplied ideal-sum formula is assumed.

Original ideal inclusions now give native cochain maps between the SAME
quotient Cech complexes, with identity and composition laws. The complete
check remained within the original 180-second cap (135.08 s); no cap raised.

The extended coefficient-ideal RING quotient is identified R-linearly with
the literal coefficient-ideal MODULE quotient, including mk and factor maps.
The native coefficient-adic quotient functor is proved right exact by actual
representatives; injectivity preservation is NOT asserted.

Coefficient reduction for arbitrary Finsupp exponent sets is identified with
quotient by I·top using FINITE SUPPORT, not finiteness of the exponent set.
This is the free-row algebraic input, not a completed-cohomology theorem.

Focused Lean 4.28 checks: IdealQuotientCochainTransitionV2 135.08 s;
IdealPowerKernelModelV3 10.42 s; ChartsModuleQuotientV3 4.66 s;
CoefficientAdicQuotientRightExactV2 2.92 s; FormalFreeFinsuppQuotientV1 5.67 s.
Standard axioms only propext, Classical.choice, Quot.sound. Fixed serialized
180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB. Exact
checked bytes only; failed intermediate versions excluded.

Remaining: original thickening global-section tower comparison, actual adic
row joins and coefficient reduction/free-row naturality, inverse-limit/formal
comparison, projective henselian effectivity, descended geometric connectedness,
and unrestricted-source H0/Weierstrass. No global audit/build or CI pass.

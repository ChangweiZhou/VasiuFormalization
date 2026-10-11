# Actual identity first jets

For an original AbelianSchemeCore over Spec R with smooth relative dimension one, every base point has affine identity charts with a produced regular parameter generating the actual identity ideal. The actual section map on rings is a split augmentation. Its conormal comparison sends [x] to 1 tensor dx, and the regular parameter induces a coefficient-linear equivalence from the base section ring to the identity pullback of affine differentials, sending one to 1 tensor dt. R is any commutative ring; no chart, augmentation, conormal isomorphism, or basis is supplied to the endpoint.

The seven new sources passed focused local checks. All 15 distinct
axiom reports contain only propext, Classical.choice, and Quot.sound. Exact
source hashes, source-matched receipts, and log hashes are in source-manifest.json.
The fixed one-thread, 6500 MB, 180-second per-file bounds and the default Lean
heartbeat limits were retained. No accepted mathematical source was rerun.

The construction reuses the established Cartier chart and ideal quotient APIs.
It first constructs the literal chart augmentation and identifies its kernel
with the original identity ideal. The split conormal equivalence is then combined
with the regular-principal conormal calculation and the quotient augmentation.
The final basis is attached to the chart actually produced by the original
abelian scheme's identity section.

The preceding global identity differential comparison and whole-preimage frame
checkpoint cf511b59 remains unchanged. This tranche adds explicit first-jet data
on the actual section rings.

This is an affine section-ring first-jet theorem. Its identification with the original identity differential sheaf's section presentation remains separate. Relative Riemann-Roch, global sections and base change for powers of the original identity divisor, and arbitrary-family local Weierstrass presentation existence remain open. Finite-thickening rank does not establish global H0. The independent canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension also remain open. M1 and Target M are incomplete; finite quotients retain smooth finite-type geometry and full EP belongs to the inverse limit.

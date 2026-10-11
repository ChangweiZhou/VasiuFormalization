# Actual affine principal-parts sheaf sections

The actual categorical principal-parts sheaf P_n now has literal sections C/(t^n) on produced original affine Cartier charts. The comparison is linear over the original coordinate ring and sends the original sheaf projection of a frame multiple to its residue coefficient. The evaluated original sequence is exact on these charts and the projection is surjective there. On a produced original identity chart over a base affine open, actual sections of P_n have exactly n base-ring coefficients, with inverse given by the original sheaf projection of the truncated polynomial times its positive-divisor frame.

The affine tilde functor is a left adjoint and preserves cokernels. Its
unit is an isomorphism; counit naturality identifies a cokernel between
genuinely trivial affine module sheaves with the tilde cokernel of their
actual section map. The comparison retains the original projection.

The accepted original-frame pullback isomorphism supplies the necessary
trivialization on the canonical Spec chart of the original affine open.
The restriction/pullback natural isomorphism transports both exactness and
surjectivity back to the literal original section maps. The first
isomorphism theorem then gives the original coordinate-ring linear quotient.
Composing with the already checked original principal-parts and jet
coefficient producers gives the stated residue and n-coefficient formulas.

Eleven local source checks and twenty standard-only axiom reports are
recorded. The bounds remained one thread, 6500 MB, 180 seconds per file,
and default Lean heartbeats. Two harmless lints are retained: an unused simp argument in the first
foundation and the explicit identity-preimage witness binder in the final
coefficient theorem. No accepted source was rerun and no hosted CI
was used.

This proves affine local liftability and the actual sheaf-section comparison; global principal-parts liftability is not asserted. H1(O_A), positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

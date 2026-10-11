# Actual successive identity-ideal layers

An actual smooth relative-dimension-one AbelianSchemeCore over Spec R has, near each base point, one constructed identity chart with a regular parameter whose original differential is a frame. On that same chart every successive layer of the literal original identity ideal is identified with the actual base section ring, sending one to the literal class of the nth parameter power. These layers are kernels of the actual quotient transitions. A constructed unit comparing two regular parameters acts on the nth layer by the nth power of its augmentation. R is an arbitrary commutative ring.

Multiplication by t^n gives the generic equivalence C/I with the image of I^n
in C/I^(n+1). Cancellation by regular t^n computes the required colon ideal.
The actual augmentation identifies C/I with the original coefficient ring.
The scheme endpoint retains the literal ideals of A.one.ker^n on its produced
affine chart and reuses the original parameter differential frame.

The parameter-change proof constructs the unit from equality of the two
regular principal kernels. Multiplication in the actual quotient shows that
only its augmentation acts on each successive layer, with exponent n.

Three new sources passed focused local checks. All seven axiom reports use only
propext, Classical.choice, and Quot.sound. Exact source hashes, source-matched
receipts and log hashes are in source-manifest.json. Resource limits stayed at
one thread, 6500 MB, 180 seconds per file and default Lean heartbeats.

The complete truncated-jet coordinate basis is the next local algebra step. Global H0 and base change for O(n[e]), relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. Infinitesimal-layer bases do not supply global pole sections. M1 and Target M remain incomplete; finite quotients have smooth finite-type geometry, while full EP belongs to the inverse limit. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate obligations.

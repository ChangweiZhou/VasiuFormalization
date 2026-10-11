# Actual structural pushforward over an integral base

For the original AbelianSchemeCore over any integral base S, the actual structural map O_S to the pushforward of O_A is an isomorphism: its component on every open U is the original structural pullback from Gamma(S,U) to Gamma(A,f-inverse(U)). The global inverse is restriction along the original identity. For an arbitrary base, every actual field fibre has canonical global functions K, and field-change pullback is exactly the supplied field homomorphism under those canonical identifications.

Geometric connectedness survives arbitrary base change by the canonical
iterated-pullback isomorphism. The actual field fibres inherit smoothness,
properness and the original identity section. Their constant global
functions are compatible with actual comparison maps induced by field maps.

A section of a reduced scheme is detected by its residue-field evaluations,
so all field-valued points detect equality of global sections. Fibre
constancy then proves that a function on the original abelian scheme equals
the pullback of its restriction along the identity. Smoothness over an
integral base supplies the required reducedness without an extra hypothesis.

The existing commutative-group-scheme base change is promoted to an actual
AbelianSchemeCore using the proved geometric-connectedness theorem. Applying
the global-functions result to each open base change and the canonical
pullback-restriction isomorphism proves bijectivity of every literal section
map. The empty open is handled too. The maps assemble into the original
structural natural transformation, now proved to be an isomorphism.

Nine exact local checks and thirty standard-only reports are recorded in
source-manifest.json. Bounds remained one thread, 6500 MB, 180 seconds per
file, and default Lean heartbeats. No hosted CI or accepted-source rerun.

This closes degree-zero structural pushforward for integral bases and actual field-fibre compatibility. It does not establish structural pushforward over arbitrary nonreduced bases, higher-cohomology base change, positive identity-divisor section ranks, relative Riemann-Roch, or arbitrary-family local Weierstrass presentation existence. Those remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

# Actual origin geometry

## Actual affine restriction and the regular origin ideal (2026-10-10)

Every origin-preserving isomorphism between the actual projective Weierstrass
curves now restricts to a unique isomorphism of their actual affine charts.
Chart preservation follows from the proved description of the origin
complement; it is not an extra hypothesis. If the original isomorphism is over
the coefficient base, the affine restriction is over that same base. No field,
reducedness, ellipticity or group-compatibility hypothesis is added.

For the full Y-chart equation, the explicit element
 d = 1+a1*u+a3*v-a2*u^2-a4*u*v-a6*v^2
satisfies v*d=u^3 and restricts to 1 at the actual origin. On D(d), u is regular.
The original Y-chart augmentation has kernel (u,v), and its extension to that
neighbourhood has kernel exactly (u). This proves the actual regular local
origin-ideal presentation over arbitrary commutative coefficient rings.

Three new proof sources and focused verification passed under unchanged
resource bounds, with no proof-hole warning. All four endpoint axiom reports
contain only propext, Classical.choice and Quot.sound. Exact accepted hashes,
receipts and logs are in verification/weierstrass-origin-geometry-20261010.
Earlier failed affine drafts were excluded; the published explicit-parameter
and inverse-normalized body is the one checked by those clean reports.

These results are prerequisites for recovering admissible variable changes
from geometric overlap isomorphisms. They do not yet prove the required
pole-order filtration or remove the supplied local-presentation hypothesis.
The next bounded producer identifies the original affine x,y coordinates on
the punctured origin neighbourhood using the actual parameter. Relative
Weierstrass existence for arbitrary elliptic schemes and canonical modular
arithmetic descent remain separate obligations. Their precise distinction is
recorded in docs/NEXT_CANONICAL_MODULAR_GEOMETRY.md. No canonical generic tower,
full Hecke action, reciprocity or healthy-regular full-limit EP completion is
claimed. Finite quotients retain smooth finite-type geometry and the specified
extensible-pair property; full EP belongs to the inverse limit.


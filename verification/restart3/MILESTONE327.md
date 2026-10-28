# M327 — Actual adic right-exact row and original chart scalar comparison

For the ORIGINAL projective ideal over a noetherian coefficient ring, the
homogeneous augmentation and its image/free/quotient short exact row are
produced. Applying the literal coefficient-power quotient functor gives a
right-exact native cochain row at every power. Injectivity after quotient is
NOT claimed. The native short-complex right-exactness receiver is checked.

The actual affine coefficient-thickening scheme isomorphism now commutes
with the original tower transitions. On each pulled-back original affine
open, the actual section-ring quotient comparison is an R-algebra equivalence
for the literal structural R-actions, without a flatness assumption.

The actual projective thickening's kernel-image isomorphism yields chart
section-ring equivalences compatible with restrictions. No supplied
kernel-ideal=sum formula is assumed. Free Laurent weight modules modulo the
coefficient ideal are identified with the SAME weight modules over R/I;
the equivalence reads back the actual coefficient map.

Focused Lean 4.28 checks: ShortComplexRightExactV1 12.92 s;
OriginalAffineCoefficientQuotientTransitionV3 4.96 s;
ProducedRightExactRowV1 4.10 s; WeightQuotientV2 6.10 s;
OriginalScalarV2 7.74 s; ImageChartSectionsV1 8.54 s.
Standard axioms only: propext, Classical.choice, Quot.sound.
Serialized fixed 180 s / 200000 heartbeats / 20000 synthesis heartbeats /
6500 MB. Exact successful checked bytes only; failed versions excluded.

Remaining: global original thickening Cech tower comparison, original-row
pro-kernel join and inverse-limit/cohomology comparison, projective henselian
effectivity, descended geometric connectedness, unrestricted-source relative
H0/Weierstrass. The N=1 augmented top quotient is not native H0. No global
build/audit or CI pass is claimed.

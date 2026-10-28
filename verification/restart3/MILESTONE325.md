# M325 — Actual image-row adic kernel control and free-row coefficient maps

For the SAME original homogeneous matrix Cech image inclusion, one uniform
coefficient-adic shift kills the kernel of the high-level quotient inclusion
after transition to the lower level, in EVERY degree and integral weight.
The controlled preimages are supplied by the proved polynomial Artin–Rees
construction, not by a new assumption. This is degreewise control, not
cohomology/inverse-limit exactness or formal functions.

For an ORIGINAL affine family, its actual coefficient thickening is identified
with the spectrum of the original global-section coefficient quotient, with
literal projection readback and section-ring equivalence (no flatness).
Transition naturality of that affine equivalence is still under checking.

The actual top Laurent QUOTIENT has explicit finite coordinates and is free;
coefficient RingHom maps on actual Laurent weight terms commute with chart
restrictions and the ordered differential. Important boundary: for N=1 the
top quotient includes the augmented incoming polynomial term and is NOT
silently identified with native H0. Free-row completion remains open.

Focused Lean 4.28 checks: OriginalAffineCoefficientQuotientV2 12.57 s;
FormalFreeTopFiniteCoordinatesV1 3.87 s; FormalFreeCoefficientMapV1 3.52 s;
CoefficientAdicImageKernelControlV1 2.80 s;
ProjectiveAdicImageCochainKernelControlV1 6.37 s. Printed axioms only propext,
Classical.choice, Quot.sound. Fixed serialized 180 s / 200000 heartbeats /
20000 synthesis heartbeats / 6500 MB. Exact checked bytes only.

Still open: right-exact actual adic rows, full geometric thickening/kernel
comparison, scalar quotient/naturality joins, inverse-limit/formal comparison,
projective henselian effectivity, descended geometric connectedness, and
unrestricted-source H0/Weierstrass. No global audit/build or CI pass claimed.

# M328 — Original thickening global-section tower and produced pro-kernel control

For every literal coefficient thickening X_n of the ORIGINAL projective
closed subscheme, its actual global sections are R-linearly equivalent to
the zero-kernel of the quotient Cech complex for its produced kernel ideal
K_n. The equivalence commutes with the ORIGINAL geometric tower restrictions
and actual canonical ideal-inclusion maps. Structural R-actions are literal.
No kernel-ideal=sum formula is supplied or assumed.

Actual pulled-back affine chart sections are identified R-linearly with
the original section module modulo the coefficient ideal. The original
image-isomorphism chart comparison is upgraded to an R-algebra equivalence.
These are local comparisons without flatness, not global base-change claims.

For the SAME produced homogeneous augmentation of the original projective
ideal, the actual image/free/quotient row is right exact modulo all coefficient
powers, and one uniform shift kills every left-kernel defect under the
high-to-low transition, across all cochain degrees. No injectivity after
quotient is asserted. This is degreewise pro-kernel control, not exactness
of a cohomology inverse limit.

Focused Lean 4.28 checks: GlobalSectionsKernelV2 12.23 s;
OriginalModuleV1 4.76 s; ImageChartScalarV1 6.61 s;
ProducedProExactRowV2 4.60 s. Standard axioms only propext, Classical.choice,
Quot.sound. Fixed serial 180 s / 200000 heartbeats / 20000 synthesis heartbeats /
6500 MB. Failed candidates excluded; exact checked bytes preserved.

Remaining: comparison of the produced K_n chart complex with the original
complex modulo coefficient powers, completion/cohomology comparison,
projective henselian effectivity, descended geometric connectedness and
unrestricted-source H0/Weierstrass. No global audit/build or CI pass.

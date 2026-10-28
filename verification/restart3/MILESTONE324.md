# M324 — Actual affine thickening sections and adic cochain interfaces

For an ORIGINAL affine open of an arbitrary family over Spec R, the literal
pullback along Spec(R/I) is covered by the constructed spectrum of its original
section ring modulo the extended coefficient ideal. Its range is EXACTLY the
preimage of the original open. The actual section-ring equivalence sends the
original projection pullback to the quotient map. No flatness is assumed;
this is AFFINE-local, not a global nonflat H0-base-change assertion.

The native coefficient-adic quotient functor produces cochain quotients and
high-to-low transitions of the SAME existing image/shifted Cech complexes,
with the actual image inclusion. The prior huge reconstruction was replaced
by native functorial mapping, without cap changes. The matrix-image quotient
kernel is killed by the uniform high-to-low transition. This is term-level
control, not derived/inverse-limit exactness.

Original ideal-sheaf quotient maps commute with actual chart restrictions
and the ordered differential. Also all-negative coefficients kill actual top
Laurent boundaries, proving injectivity of the existing top-generator map;
the top quotient is now equivalent to the actual negative-weight module.
No free-row completion comparison is asserted yet.

Focused Lean 4.28 checks: MatrixQuotientTransitionV4 6.93 s;
IdealQuotientTransitionDifferentialV1 17.21 s; ChartsAffineQuotientV2 12.61 s;
ChartsOriginalOpenV2 5.31 s; ChartsOriginalSectionsV1 6.91 s;
CoefficientAdicCochainFunctorV1 4.80 s; ImageCochainFunctorApplicationV1
4.23 s; FormalFreeTopCoefficientV2 4.75 s. Standard axioms only propext,
Classical.choice, Quot.sound. Fixed serialized 180 s / 200000 heartbeats /
20000 synthesis heartbeats / 6500 MB. Failed candidates/artifacts excluded.

Remaining: actual coefficient-thickening/projective-kernel model and scalar
quotient alignment, adic row/inverse-limit comparison, free-row coefficient
naturality, projective henselian effectivity, descended geometric connectedness,
unrestricted-source H0/Weierstrass. No global audit/build or CI pass claimed.

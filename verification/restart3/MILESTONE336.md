# M336 — Actual ordered linear realization and tuple insertion identity

The actual finite-support alternating tuple realization of ordered Laurent
cochains is now R-linear, with literal sorted-chart and coefficient readbacks
and preservation of the SAME integer weight.

For every tuple cochain below the top tuple length, the actual insertion
satisfies h d + d h = id. This is an identity on all tuple cochains, not just
cocycles. At tuple length one it uses the AUGMENTED length-zero incoming
term, so it does NOT assert native H0 vanishing. Transfer to the actual
ordered native positive-degree complex remains separate work.

Canonical projective quotient-transition composition is checked once for
arbitrary symbolic ideals, to avoid expanding large actual thickening kernel
ideals in downstream proofs. Full actual geometric tower coherence remains
open until its focused joins pass; prior failed candidates are excluded.

Focused Lean 4.28 checks: TransitionLinearCompV1 82.45 s;
OrderedLinearRealizationV1 3.33 s; InsertionHomotopyV2 1.87 s.
Standard axioms only propext, Classical.choice, Quot.sound. Fixed serial
180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB.
The first two terminal receipts survived an interruption; the third was
checked afresh under a new candidate name. Exact successful bytes only.

Remaining: actual geometric tower coherence, ordered linear contraction and
finite residual, native coefficient-coordinate/completion comparison,
projective henselian effectivity, descended geometric connectedness and
unrestricted-source H0/Weierstrass. No formal-functions theorem, global
audit/build or CI pass claimed.

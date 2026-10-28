# M337 — Actual termwise thickening tower and ordered fixed-weight homotopy

The original geometric thickening quotient-term equivalences commute with
literal high-to-low coefficient-power transitions and canonical K_n-to-K_m
ideal quotient maps. This termwise result is checked using a symbolic
composition lemma; the resource-heavy full cochain-square wrapper remains
uncertified and is not included.

The actual ordered finite-support realization commutes with the differential.
Sorted restriction of the actual tuple insertion is R-linear and preserves
the SAME fixed integer weight. Its h d + d h identity is now checked on the
actual ordered fixed-weight terms. The native version explicitly concerns
positive middle cochain degrees (q+1 with q+2<N).

The length-one formula has an augmented length-zero term and is NOT native
H0 vanishing. Top-degree residual and H0 completion comparisons remain
separate; no completed homology theorem is asserted here.

Focused Lean 4.28 checks: QuotientTermNaturalityV2 18.95 s;
OrderedInsertionHomotopyV1 3.73 s; WeightInsertionHomotopyV1 3.13 s.
Standard axioms only propext, Classical.choice, Quot.sound. Fixed serial
180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB.
Exact successful source bytes only; failed full-square candidates excluded.

Remaining: literal original Γ-tower join, completed contraction/finite
residual and native coefficient-coordinate comparison, canonical original
cohomology-completion comparison, projective henselian effectivity,
descended geometric connectedness and unrestricted-source H0/Weierstrass.
No formal-functions theorem, global audit/build or CI pass claimed.

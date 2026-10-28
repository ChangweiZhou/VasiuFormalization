# M335 — Actual linear Laurent insertion and native top representative naturality

The accepted finite-support tuple insertion is now an actual R-linear map,
with uniquely specified original Laurent-coefficient readback and preservation
of the SAME integer weight. This is the concrete linear input for a
completion-stable contraction, not yet an ordered cochain homotopy or a
completed free-homology theorem.

For actual ModuleCat short-complex maps with zero outgoing differential,
the native top-homology/range-quotient equivalence is natural for the literal
middle-component quotient map. The proof uses actual opcycles projections
and representatives, not an arbitrary chosen free-module equivalence.

Opaque component readbacks for the produced geometric cochain isomorphism
and native coefficient transition are checked independently. The full tower
coherence proof is still open under the fixed resource caps; failed term
and full-square candidates are excluded.

Focused Lean 4.28 checks: LinearInsertionV1 2.76 s;
NativeTopNaturalityV1 3.11 s; QuotientComponentReadbackV1 9.92 s.
Standard axioms only propext, Classical.choice, Quot.sound. Fixed serialized
180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB.
Exact successful source bytes only.

Remaining: actual geometric tower coherence, ordered linear contraction and
finite residual, native coefficient-coordinate/completion comparisons,
projective henselian effectivity, descended geometric connectedness and
unrestricted-source H0/Weierstrass. No formal-functions theorem, global
audit/build or CI pass is claimed.

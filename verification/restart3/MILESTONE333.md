# M333 — Actual syzygy-kernel strictness and completed coordinate evaluation

For an actual finite homogeneous polynomial matrix over a noetherian
coefficient ring, a finite homogeneous syzygy is produced. Its controlled
localized lifts prove uniform inverse-image filtration control for the
ORIGINAL ordered kernel inclusion, simultaneously across weights and
cochain degrees. This supplies the genuine completion-exactness input for
the accepted syzygy rows; no Laurent module is assumed finite over R.

Canonical coordinate evaluation from the actual completed cochain complex,
with scalars restricted from the completed coefficient ring to the ORIGINAL
R, lands in the literal coefficient-power quotient complex. It commutes
with the actual differential and high-to-low quotient transitions.
These are actual comparison maps, not a cohomology-completion isomorphism.

Focused Lean 4.28 checks: CochainEvaluationV2 4.08 s;
KernelUniformStrictnessV2 5.59 s. Standard axioms only propext,
Classical.choice, Quot.sound. Fixed serialized 180 s / 200000 heartbeats /
20000 synthesis heartbeats / 6500 MB. Exact successful source bytes only.

Remaining: actual completed syzygy SES application and row-evaluation joins,
original geometric tower coherence (one candidate timed out under the fixed
cap and is NOT certified), Γ-to-adic-kernel join, canonical free homology
coordinate/completion comparison, projective henselian effectivity,
descended geometric connectedness and unrestricted-source H0/Weierstrass.
No global audit/build or CI pass claimed.

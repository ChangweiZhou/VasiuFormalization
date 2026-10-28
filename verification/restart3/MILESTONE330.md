# M330 — Actual completed projective initial row and coefficient-natural top coordinates

For the ORIGINAL projective ideal over a noetherian coefficient ring, its
homogeneous augmentation is produced. The SAME image/free/quotient row has
injective, exact and surjective completed maps in every cochain degree.
Uniform inverse-image filtration control is proved from the original finite
polynomial matrix and its controlled homogeneous lifts. Laurent terms are
NOT assumed finite over the coefficient ring.

The native completion exactness proof is adapted with explicit uniform
strictness replacing its finite-module Artin–Rees invocation; original
mathlib attribution is retained. The actual row consumer discharges this
strictness input, rather than assuming the desired completed exactness.
This is degreewise completed-row exactness, NOT a cohomology comparison.

Each original geometric projective thickening chart is R-linearly equivalent
to the original quotient-Laurent chart modulo the coefficient power, using
actual pullback and image charts; no ideal-sum formula is supplied. The
image-chart original restriction square is checked.

The honest H0 augmentation is injective for N>0 and an equivalence onto the
kernel only for N>1. Top quotient negative-coefficient extraction now has
literal representative readback and commutes with actual coefficient
reduction. The N=1 top quotient is still NOT identified with native H0.

Focused Lean 4.28 checks: LaurentModuleComparisonV1 8.76 s;
ControlledExactnessV1 7.71 s; ImageUniformStrictnessV2 9.15 s;
CompletedInitialRowV1 9.20 s; ImageChartRestrictionV1 4.42 s;
H0AugmentationV1 3.02 s; TopExtractionV1 5.58 s; TopReductionV1 14.48 s.
Standard axioms only propext, Classical.choice, Quot.sound. Fixed serial
180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB.
Exact successful sources only; failed candidates excluded.

Remaining: canonical actual chart/cochain quotient comparison and tower
coherence, native completed complex packaging, coefficient-natural native
free cohomology and completion comparison, projective henselian effectivity,
descended geometric connectedness and unrestricted-source H0/Weierstrass.
No global audit/build or CI pass.

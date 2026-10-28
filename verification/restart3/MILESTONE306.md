# M306 — Retained actual projective factors and normalized chart maps

The SAME produced finite affine cover of the irreducible finite-presentation
scheme now retains each schematic closure's actual closed immersion into a
polynomial projective space and its literal structural factorization. This
strengthens the existing closure producer without assuming a projective
embedding of their product.

Actual polynomial coordinate maps to native Proj have checked exact basic-open
preimages, unit-chart factorization through actual homogeneous Away evaluation,
and unit-rescaling equality. The evaluator allows independent index/ring/target
universes and has exact constants and coordinate-ratio readbacks.

A separate explicitly CONDITIONAL receiver descends finite global sections along
a proper surjection onto a reduced target, assuming finite global sections on the
source. It does not produce that source finiteness or infer reducedness.

Focused checks: ProperSurjectiveReducedSectionsFiniteV1 4.18s;
AffineSchemeRetainedProjectiveClosureV2 12.68s;
IrreducibleFiniteProjectiveChartClosuresV1 4.44s;
PolynomialCoordinateAwayEvaluationV1 5.42s; PolynomialCoordinatesToProjV1 6.16s.
Lean 4.28 fixed 180s/200000 heartbeats/synth20000/6500 MB, serialized compiler.
Printed axioms only propext, Classical.choice, Quot.sound. Failed drafts excluded.

Open: actual global Segre/product closed embedding, arbitrary proper coherence,
descended geometric connectedness, unrestricted-source relative H0/Weierstrass.
No global audit/build or CI pass claimed.

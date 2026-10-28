# M308 — Actual coordinate restriction squares and retained finite chart family

For the SAME finite affine cover, the produced projective closures now retain
Fin labels chosen before projectivization, actual closed embeddings, and exact
base structure equalities. No Proj reindexing or product embedding is assumed.

Actual coordinate maps to Proj commute with source morphisms when the literal
section and coefficient maps agree. On a common source, their composites agree
under an actual unit rescaling of pulled-back coordinates. Actual homogeneous
Away overlap ratios have invertible transition factors and exact transitions.
These are checked local inputs; they are not yet global Segre/reindexing maps.

Focused successful checks: IrreducibleFiniteFinProjectiveChartClosuresV1 4.83s,
PolynomialCoordinatesToProjNaturalityV1 3.33s,
PolynomialCoordinateOverlapRatiosV2 5.07s,
PolynomialCoordinatesCommonPullbackV2 3.72s.
Lean4.28, fixed180s/200000heartbeats/synth20000/6500MB, serialized compiler;
printed axioms only propext, Classical.choice, Quot.sound. Failed drafts excluded.

Open: global coordinate reindexing/Segre closed embedding, arbitrary proper
coherence and effective fibre-idempotent lifting, descended geometric
connectedness, unrestricted-source relative H0/Weierstrass. Finite Γ alone does
not imply fibre base change or étale effectivity. No global audit or CI pass.

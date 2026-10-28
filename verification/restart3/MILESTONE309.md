# M309 — Actual Segre affine algebra is surjective

The literal map from the target coordinate Away ring at (i,j) to the tensor
of the two ORIGINAL source Away rings is constructed. Its constants and ratio
readbacks are checked. It is surjective: the target ratios (s,j) and (i,t)
hit both factor generators, and tensor induction finishes over arbitrary R.
No replacement polynomial quotient or supplied surjectivity is assumed.

Also checked: actual arbitrary-coordinate affine open cover of polynomial Proj;
ring-target naturality of actual Away evaluation; and actual homogeneous
localization equivalence induced by a graded ring equivalence, using native
fraction representatives and inverse readbacks.

Focused successes: SegreChartCoreV1 8.47s, SegreChartMapV3 5.42s,
SegreChartSurjectiveV1 11.20s, HomogeneousLocalizationGradedEquivV2 3.04s,
ProjectiveCoordinateAtlasV2 5.09s, CoordinateEvaluationNaturalityV1 3.08s.
Lean4.28 fixed180s/200000heartbeats/synth20000/6500MB serialized checks;
axioms only propext, Classical.choice, Quot.sound. Named native tensor structures
resolved a prior elaboration-cap failure; caps were not raised. Failed drafts excluded.

This is LOCAL algebra and an actual source atlas, NOT yet a global Segre
closed immersion or projective reindex isomorphism. Product chart readbacks,
source-overlap comparison/gluing, proper coherence/effectivity, descended
geometric connectedness, unrestricted-source relative H0/Weierstrass remain open.
No global audit/build or CI pass is claimed.

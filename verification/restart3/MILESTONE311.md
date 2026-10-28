# M311 — Exact product chart cover and affine coordinate preimages

The actual tensor product charts cover the relative product of polynomial
projective spaces. Each opensRange is exactly the intersection of the two
pulled-back coordinate opens, for arbitrary small coordinate index types.

The literal Spec coordinate map has exact inverse images of target basic
opens, proved through the actual Gamma-Spec isomorphism. Its composition with
ring-induced Spec maps and normalized unit-rescaling are checked.
The native affine tensor/pullback isomorphism commutes with both original
algebra-factor maps, with both projection readbacks.

Focused checks: PolynomialSpecCoordinatesPreimageV3 6.49s;
PolynomialSegreProductChartCoverV3 5.17s; SpecTensorPullbackNaturalityV1 4.35s;
PolynomialSpecCoordinatesComparisonV1 6.66s. Lean4.28, unchanged serialized
180s/200000heartbeats/synth20000/6500MB checks. Printed axioms only propext,
Classical.choice, Quot.sound. Failed drafts excluded.

Open: actual double-tensor/source-overlap identification and global Segre
closed immersion; global coordinate reindex isomorphism; arbitrary proper
coherence and effective fibre-idempotent lifting; descended geometric
connectedness and unrestricted-source relative H0/Weierstrass.
No global build/audit or CI pass is claimed.

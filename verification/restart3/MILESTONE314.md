# M314 — Actual Segre closed immersion over the original base

The constructed global Segre morphism is a CLOSED IMMERSION over every
commutative coefficient ring, with small coordinate index types. Its inverse
image of each target coordinate open is exactly the corresponding actual
tensor-chart range. These equalities produce genuinely cartesian chart
squares; the SAME proved-surjective chart ring maps give the target-local
closed-immersion criterion.

The actual composite to the coefficient base equals the original product
structure (first projection followed by the first structure map). This is
proved using literal chart constants, not supplied as a hypothesis.

Focused checks: ProductChartPreimageV2 5.27s; SegrePreimageV1 5.03s;
SegreClosedImmersionV1 7.65s; SegreStructureV2 4.90s. Lean4.28 fixed180s/
200000heartbeats/synth20000/6500MB serialized checks; printed axioms only
propext, Classical.choice, Quot.sound. Failed earlier drafts excluded.

Next: actual retained finite-product Chow embedding and projective coordinate
reindex isomorphism. Arbitrary proper coherence, effective fibre-idempotent
lifting, descended geometric connectedness, and unrestricted-source relative
H0/Weierstrass remain open. No global build/audit or CI pass claimed.

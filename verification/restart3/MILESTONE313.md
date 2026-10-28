# M313 — Actual global Segre morphism constructed

The actual Segre morphism from the relative product of polynomial projective
spaces to polynomial projective space on pair coordinates is now constructed.
It is glued on the produced affine cover from literal tensor chart maps.
Compatibility uses the GENUINE source-overlap isomorphism and its exact
left/right projection readbacks; no gluing or overlap compatibility is assumed.
The global map has exact original chart readbacks.

Also checked: exact normalized chart agreement and the standard factor chart
inverse images of coordinate basic opens.

Focused checks: ChartAgreementV3 11.64s; OverlapProjectionsV2 18.93s;
GluedMapV1 8.75s; CoordinateChartPreimageV2 3.62s. Lean4.28 fixed180s/
200000heartbeats/synth20000/6500MB serialized checks. Printed axioms only
propext, Classical.choice, Quot.sound. Failed drafts excluded.

This milestone constructs the global MORPHISM, not yet a global closed
immersion: the global preimage/cartesian chart comparison remains to check.
Projective reindexing, proper coherence/effectivity, descended geometric
connectedness and unrestricted-source relative H0/Weierstrass remain open.
No global audit/build or CI pass claimed.

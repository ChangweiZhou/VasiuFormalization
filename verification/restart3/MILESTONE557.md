# M557 — actual idempotent U/V chart point lifting

Checked locally; publication blocked pending fresh approval. Remote remains M401.

For any commutative Q-algebra R, an actual idempotent e and the unit condition on
`e * φ(chartU) + (1-e) * φ(chartV)` produce an actual GL2 point lifting φ.
Neither chart value is required to be globally invertible. The construction uses
the native complementary-idempotent quotient product equivalence and the explicit
Laurent chart reconstructions, with exact native `Hom.pointsMap` readback.

Unit-chart candidate 6.16s/importer 8.08s; quotient gluing 4.21s/importer 3.92s;
assembled point lift 5.77s/importer 6.05s. Standard axioms only. Fixed 180s,
200000 heartbeats, synth 20000, 6500 MB, sole compiler. Exact receipts attached.
The finite-adele selector and its application are not claimed here. No adjoint
level saturation or analytic double-quotient/deck compatibility follows yet.

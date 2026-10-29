# M558 — actual finite-adele adjoint point lifting

Checked locally; publication blocked pending fresh approval; remote remains M401.

The represented quotient GL2 → adjoint is surjective on actual rational finite
adele points. The construction chooses an actual 0/1 idempotent using the local
valuation threshold on U, where U−V=1. The selected denominator is an adelic unit:
its explicit inverse is integral at every finite place. Complementary quotient
charts give an actual algebra map and its native `Hom.pointsMap` readback.
No global U-unit or V-unit assumption, point-lifting axiom, Picard vanishing, or
fppf-to-points inference is used.

Local valuation selector V3: 2.41s, importer 3.06s. Restricted-product selector
V5: 6.06s, importer 8.30s. Actual point lift V1: 7.85s; exact importer receipt
attached. Standard axioms only. Fixed 180s/200000 heartbeats/synth 20000/6500 MB,
sole compiler. Failed notation/coercion candidates excluded.

This is point surjectivity, not integral/congruence level saturation. Actual
adjoint analytic double-quotient/deck identification and canonical reciprocity
remain separate open obligations.

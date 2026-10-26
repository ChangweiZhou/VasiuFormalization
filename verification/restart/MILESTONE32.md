# Rebuilt Vasiu milestone 32 — actual target generic injection and overlap geometry

Parent remote milestone: 366e31f51af5fba8ad3dfaa3a2287fb76f5f27b9.

For every nonempty affine subopen of either actual P1 chart, the ORIGINAL target differential sections inject into the SAME original generic differential module. The proof constructs the differential frame for an etale polynomial algebra, derives etaleness of the actual affine-open restriction, and preserves the original structural K action. It assumes no frame or injection comparison.

The literal polynomial X section basic open is also proved equal to the actual intersection of the two P1 charts. Its actual finite-map preimage and original pushforward differential localization are derived, not supplied. This is the precise overlap localization needed to extend a whole-chart trace formula to all overlap sections; that extension is not silently inferred here.

An ANY-module affine-chart sections equivalence identifies the native Spec-chart global sections with ORIGINAL sections on the actual affine open, linearly over the original section ring. Coefficient normalization uses native fromSpec/appIso equations and actual image-open transport; no new differential sheaf is substituted.

All five named final files passed focused Lean 4.28 checks under unchanged limits; printed axioms are contained in propext, Classical.choice, Quot.sound. A harmless tactic-style warning is retained. No aggregate or CI pass is asserted.

Remaining: lift the chart section traces to actual restricted module morphisms; establish their generic formulas on arbitrary overlap sections using the produced localization; prove compatibility and glue. No residue or Mittag–Leffler completion claim.

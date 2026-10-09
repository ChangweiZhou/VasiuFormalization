# Graph base change and affine compatibility

The graph and product-of-graph-ideal base-change arguments in AnthropicGraphBaseChange.lean are extracted from the two named P2M/Sol sources in its header, anthropics/fermats-last-theorem commit6e837e75355538c7f80bab5b956861e86c4eacc2. Apache2.0 LICENSE and NOTICE are retained adjacent to this note. Packaging is removed; the original root theorem names and proof arguments are preserved.

AnthropicAffineCompat.lean supplies two missing Mathlib4.33 convenience statements for Lean4.28: global sections of an affine pullback form a ring pushout, and the top-section restriction map. The statements are from Mathlib db584cd6d46c92f209a44c0f1c829460d327499d, AlgebraicGeometry/Morphisms/Affine.lean and AlgebraicGeometry/Restrict.lean, by Andrew Yang, Apache2.0. Their proofs here use the recipient's existing affine-diagram limit preservation and restriction arrow isomorphism directly. The unsupported newer transparency option in the comap-multiplication donor extraction is removed.

Validation: AnthropicAffineCompat and the corrected AnthropicIdealSheafComapMul passed in session16633, tag20261009T042445Z (2.031s and3.976s). AnthropicGraphBaseChange passed in session38457, tag20261009T043045Z (2.169s). These are focused producer checks; no new mathematical assumptions or audit modules are introduced.

# Full tower geometry and generic comparison

Five new Lean sources passed focused checks under the unchanged bounds.
Existing accepted artifacts were reused; no additional artifact closure or
accepted auxiliary audit was needed. Source hashes and captured successful
receipts are in source-manifest.json. Existing negative guards are unchanged.

The unbundled tower geometry derives full flatness and surjectivity from a
surjective finite-model comparison, and the carrier constructor additionally
derives the actual pro-etale projection. Levelwise extension remains explicit.

The actual generic fibre is proved to be the generic-base limit of its finite
generic fibres. An independently supplied generic limit is then uniquely
isomorphic to it, with the exact prescribed projections. The final consumer
constructs the corrected Target-M input from this comparison.

The independent canonical generic tower, its finite comparisons, prescribed
Hecke compatibility, healthy-regular extension and actual finite ambient
comparison remain application obligations. No full-model Smooth or finite
extension property is asserted. This is not M1 or Target-M completion.

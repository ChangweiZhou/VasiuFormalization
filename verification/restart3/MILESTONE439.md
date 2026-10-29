# M439 — Named Amitsur imports unblock actual P0 dependency cone

Verified.FaithfullyFlatAmitsur now imports four precise Mathlib modules instead of the aggregate Mathlib root. All theorem statements and proof bodies are unchanged; no resource overrides were added. The immutable candidate passes in 6.34s and the actual importer build in 5.63s. A 2.85s focused readback confirms exact_amitsur and the two unique-lifting declarations use only standard axioms.

Exact original bytes and both historical source-edit provenance records are preserved. Their source-only status is historical and superseded by the successful receipts here. The failed intermediate candidate is not promoted. This is a focused dependency repair, not completion of the P0 migration or construction of its remaining geometry/extension inputs.

Checked and cached locally only; publication remains blocked pending fresh destination approval. No compiled artifacts.

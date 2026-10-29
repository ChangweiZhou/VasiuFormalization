# M475 — Explicit real provider for the GL₂ Deligne axioms

Vasiu.GL2DeligneAxioms adds only Mathlib.Data.Real.Basic, restoring the actual real scalar type and instances after upstream import narrowing. All original declarations and proof bodies remain unchanged. Full candidate 22.29 seconds at fixed limits; exact importer and six endpoint axiom readbacks accompany the packet, standard axioms only.

The existing Cartan positivity, scalar anti-collapse, rational Lie simplicity and no-compact-factor arguments are retained with their original scope. This is a dependency repair, not a new canonical-model construction or completion of live P0 migration. Original bytes, provider provenance and harmless warnings are retained. Checked locally only; publication awaits fresh destination approval. No compiled artifacts.

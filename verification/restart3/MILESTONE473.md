# M473 — Explicit rational scalar provider for the Hodge morphism

Vasiu.ModularCurveHodgeMorphism adds only Mathlib.Algebra.Algebra.Rat, restoring the native rational-to-real scalar structure after upstream import narrowing. Original declarations and proof bodies remain unchanged. Candidate 4.41 seconds at fixed limits; exact importer and seven endpoint axiom readbacks accompany the packet, standard axioms only.

The readbacks cover the actual Hodge matrix, weight and polarization data. This repairs an exact live Boundary prerequisite; it neither constructs the missing canonical modular comparison nor completes P0 migration. Original bytes and provider provenance are retained. Checked locally only; publication awaits fresh destination approval. No compiled artifacts.

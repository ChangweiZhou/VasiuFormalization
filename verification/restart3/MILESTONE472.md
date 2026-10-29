# M472 — Explicit complex provider for modular cocharacters

Vasiu.ModularCurveCocharacter adds only Mathlib.Data.Complex.Basic, restoring the actual complex algebra and imaginary-unit provider after upstream import narrowing. All original declarations and proof bodies remain unchanged. Candidate 9.23 seconds at fixed limits; exact importer and separate endpoint axiom readbacks accompany the packet, standard axioms only.

The readbacks cover the existing linear/adjoint cocharacters, conjugator inverse laws, matrix conjugacy, stabilizer and reflex-field calculation. Harmless tactic warnings, original bytes and provider provenance are retained. This does not identify a new canonical Shimura model or complete the live P0 migration. Checked locally only; publication remains pending fresh destination approval. No compiled artifacts.

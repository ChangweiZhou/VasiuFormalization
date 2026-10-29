# M464 — Exact separated-spectrum projector imports

Verified.SeparatedSpectrumProjectors replaces the aggregate Mathlib import with precise linear-map/submodule, polynomial, coprime and tactic providers, including the native endomorphism algebra and noncommutative polynomial evaluation simp theorem. All mathematical statements and proof bodies remain unchanged.

Candidate 7.90 seconds, exact importer 6.50 seconds, five axiom readbacks 2.79 seconds at fixed limits, standard axioms only. Pairwise-unit separation and the annihilating-polynomial premises remain explicit. Harmless unused-variable warnings remain. Original bytes and import provenance are retained, failed earlier candidates excluded.

This is an exact Boundary prerequisite repair, not completion of the pending live P0 migration. Checked locally only; publication awaits fresh destination approval. No compiled artifacts.

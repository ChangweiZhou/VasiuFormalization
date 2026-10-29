# M445 — Exact FPQC finite-torsor import repair

Concrete.FpqcFiniteGroupTorsor explicitly imports Smooth.Fiber for the native étaleness criterion formerly leaked by the aggregate Mathlib import. All original statements and proof bodies are unchanged; no resource options added. Candidate6.66s, importer6.89s, four standard-axiom endpoint readbacks8.40s.

Original bytes and historical edit provenance are retained. Actual étaleness/formal smoothness, cocycle and finite-level quotient endpoint remain exactly conditional on their original genuine torsor hypotheses. This is a P0 prerequisite repair, not construction of the source/tower or completion of live migration.

Locally checked only; publication awaits fresh destination approval. No compiled artifacts.

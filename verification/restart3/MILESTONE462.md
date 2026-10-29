# M462 — Fraction-field schematic closure at fixed caps

Open.FlatSchematicClosureTarget now checks with 200000 heartbeats and 20000 synthesis heartbeats, 180-second wall-clock and 6500 MB limits. The original scoped million/400000 overrides are reduced, and the tensor compatibility zero/add branches use explicitly typed linear maps rather than expensive generic hom-class synthesis. All original hypotheses, declarations and remaining proof structure are retained.

Full candidate checks in 21.88 seconds; exact importer in 17.00 seconds. Three endpoint axiom readbacks (comultiplication stability under flatness, the Dedekind producer, and same-generic-fibre uniqueness) use only standard Lean axioms. This is the integral-domain fraction-field closure theorem, not the reduced-base pi-localization theorem; flatness remains explicit except in its existing Dedekind producer.

Original bytes and precise edit provenance are retained; the failed cap-only candidate is excluded. This repairs the next exact nine-root Boundary prerequisite, not the still-unapplied P0 live-consumer migration. Checked locally only; publication remains blocked pending fresh destination approval. No compiled artifacts.

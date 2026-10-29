# M446 — Exact adjoint-group real scalar imports

GL2AdjointGroup explicitly imports Real.Basic and Algebra.Rat, supplying the real ring and rational algebra instances formerly obtained transitively. All mathematical statements/proof bodies remain unchanged. Candidate22.74s, importer23.68s, five standard-axiom readbacks6.93s at fixed caps.

The original exact source and both historical import-edit provenance records are retained. The central quotient presentation and real Hodge factorization are checked; the existing StandardAdjointQuotientFppfTheorem argument in adjointCentralQuotient is not silently discharged. This prerequisite repair is not completion of P0 live migration.

Checked locally only; publication pending fresh destination approval. No compiled artifacts.

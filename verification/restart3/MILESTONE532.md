# M532 — Exact integral matrix lifting dependency with named tactics

Replaced only the Mathlib.Tactic aggregate import in External.FLT.IntegerMatrixLifting with four named providers. Original proof bodies and FLT attribution unchanged; exact original/provenance retained. Candidate5.68 seconds, importer5.35 seconds and corrected two-endpoint readback4.97 seconds passed with standard axioms under fixed limits. The first readback used an incorrect namespace and is excluded; source proof was not at fault.

Retains the actual special-linear reduction lifting and GL₂ mod-three surjectivity theorems. Only five required official CongruenceSubgroups outputs were restored without compiler; no aggregate build. This is the focused reduction-kernel dependency, not full period quotient faithfulness. Checked locally only; publication blocked pending fresh approval. No remote retry or compiled artifacts.

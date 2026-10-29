# M507 — Exact period-pair definitions with named imports

Replaced only the aggregate Mathlib import in External.FLT.PeriodPairUniformizationDefinitions with seven named providers. Every definition/proof and the Apache/source-commit attribution are preserved; original bytes and exact provenance are included. Candidate checked in 6.76 seconds, actual importer in 4.36 seconds, six standard-axiom readbacks in 14.20 seconds, under the fixed resource limits. Two earlier attempts stopped on missing official Mathlib outputs before elaboration; only 28 required official outputs were restored, with no compiler or aggregate build.

This repairs the first dependency of the narrowly restored 22-source MarkedPeriodComparison cone. IsUniformization and JSurjective remain predicates; no uniformization or surjectivity proof is inferred from these definitions. Separate historical source proofs of j-surjectivity and period-model existence remain to be integrated and checked; they are not claimed mathematically absent.

Checked locally only. Publication remains blocked pending fresh exact-destination approval; no remote retry, failed candidates or compiled artifacts.

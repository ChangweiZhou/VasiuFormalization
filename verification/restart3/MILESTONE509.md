# M509 — Actual finite-base quasi-compactness consumer

Repaired the same-path StandardModularVa3AmbientQuasiCompact consumer to import only the corrected actual production input. The original finite-base-change quasi-compactness proof is retained, with a new unconditional specialization using the existing input field. Candidate checked in 14.22 seconds and importer in 14.41 seconds; both endpoints use standard axioms under fixed caps.

The two historical descended-component endpoints require missing source/component/descent data and are not re-exported. Exact original bytes and removal provenance are preserved. This repairs a third reviewed historical consumer, not the remaining callers or source construction.

The accompanying source review clarifies the N gap: a general normal-flat/dense-generic clopen grouping argument already exists. The missing join is the arbitrary test-class semantics/open stability (and separate healthy extension law), not the absence of geometric clopen grouping. This review is source evidence, not new compiler certification.

Checked locally only; publication blocked pending fresh approval. No remote retry or compiled artifacts.

# M556 — Actual adjoint point lifts over every rational-algebra field

Proved adjointQuotient_fieldPoints_surjective for every field equipped with its native rational algebra structure, including the rationals. The proof chooses the nonzero U or V chart using U−V=1, extends the actual coefficient map to that localization, evaluates the explicit Laurent reconstruction at unit1, and proves the lift composes to the original adjoint point.

No Hilbert90/Pic assumption or inference from fppf sheaf surjectivity is used. CandidateV2 passed8.32s/importer8.13s, five standard-axiom readbacks under fixed limits. V1 bundled-coercion rewrite failures excluded.

Finite-adele lifts still require genuine idempotent chart patching/integrality; neither chart value is assumed globally invertible. Exact adjoint level saturation and analytic deck compatibility remain open. Checked locally only; publication blocked pending fresh approval, no remote retry or compiled artifacts.

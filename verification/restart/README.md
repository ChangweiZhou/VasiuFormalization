# Vasiu reconstruction after executor loss

This directory records a **new reconstruction**, not recovery of the missing
415-source checkpoint. The durable starting commit is
`ea7784ca5afaa0e29d313ce3c4a1cd021c800ea3` in
`ChangweiZhou/VasiuFormalization`.

The first selected recheck target is the original differential-valued
principal-parts boundary, `AbelianCurveDifferentialDerivedObstruction`.
`baseline-focused-sources.json` records exact Git blob identities and SHA-256
hashes for its 118 transitive project-source prerequisites (including target).
No repository-wide semantic audit or broad build is performed.

Toolchain: official Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`; pinned Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` and the original lake manifest.
The official archive and binary verification is recorded separately under
`RECOVERY_RECEIPT.json`. The runtime version smoke test passed.
That test is not a theorem check.

Focused theorem checking uses one Lean process, 180 seconds, 6500 MB,
200000 heartbeats, and 20000 synthesis heartbeats. A named olean is generated
only to satisfy a genuine downstream import. Each completed check writes an
individual source hash, command, log, elapsed time and exit-code receipt.

New proofs will be published as small independently checked milestones to the
existing Vasiu branch, with remote verification. No missing historical file,
check, theorem, or complete package is claimed to have been restored.
Faltings work remains paused and untouched.

## Published milestone 01

`ModuleForgetExact.lean` passed its focused check and separate standard-three-axiom check. It establishes finite-colimit preservation for forgetting module structures, not geometric pushforward exactness. No aggregate build or recovery of the lost checkpoint is claimed. Receipts use repository-relative paths; the external historical recovery location is redacted. Exact Lean source bytes are unchanged.

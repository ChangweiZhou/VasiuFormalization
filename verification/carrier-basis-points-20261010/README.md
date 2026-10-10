# Actual Drinfeld-basis and level-point transport

Three focused source checks passed under Lean 4.28, one thread, 6500 MB and
180 seconds per file. The source hashes in check-results.json match the exact
published files. The logs are the actual captured compiler logs, including
empty output where Lean emitted no diagnostics. Successful source receipts
are selected from their named batches; later failed consumers are not claimed
successful and are excluded from this checkpoint.

The actual carrier change preserves the intrinsic Drinfeld-basis ideal
condition in both directions, and gives a natural equivalence on literal
level points. The generic representing-algebra construction is also checked.
Its concrete carrier specialization and the prescribed-marking fibre and
transition comparisons remain pending. No canonical Shimura comparison,
arbitrary-family descent, full-tower EP, M1 or Target M completion is claimed.

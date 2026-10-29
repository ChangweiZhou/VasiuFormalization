# M387 — Corrected bounded verification of three restored native dependencies

Three restored legacy dependencies contained source-local heartbeat overrides beyond command defaults. M385/M386's blanket unchanged-cap wording did not distinguish those old overrides from the new probes. The exact correction is recorded in legacy-cap-correction/README.md, retaining original receipts/logs/source bytes and old/new hashes. Mathematical kernel successes are not reclassified as failures.

Only source-local resource settings changed: maxHeartbeats 200000 and synthInstance.maxHeartbeats 20000. Exact rechecks passed: StandardModularFineLevelThreeScheme 17.78s; StandardModularIntegralLevelThreeAlgebra 13.21s; StandardModularIntegralUniversalCurve 32.93s. Walltime180s, memory6500MB and sole compiler unchanged. No mathematical declaration changed. A local focused-source precheck now rejects excessive source-local options before compiling the particular next dependency; this is not a global audit or endpoint registry.

No new M1/Target M theorem is claimed. The current P1/native comparison and P0 actual-consumer migration remain open. This milestone corrects verification provenance promptly and preserves prior history.

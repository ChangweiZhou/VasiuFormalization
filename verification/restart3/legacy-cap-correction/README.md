# Narrow verification correction: restored native Y-chart dependency settings

Discovered 2026-10-29 during the requested M382 hostile-audit response. This concerns only the three restored native dependency modules listed in SOURCE_CHANGES.json, not a repository-wide audit.

M385 and M386 milestone notes described unchanged fixed caps without distinguishing command defaults from pre-existing source-local overrides. That description was incomplete: StandardModularFineLevelThreeScheme set maxHeartbeats=800000 and synthInstance.maxHeartbeats=200000; StandardModularIntegralLevelThreeAlgebra and StandardModularIntegralUniversalCurve each set 1600000/400000. Their original successful dependency checks therefore were not uniformly bounded by 200000/20000 despite those command-line defaults. The original receipts accurately record commands but do not by themselves report effective source-local options.

All NEW milestone probe files remained at the stated 200000/20000 settings. The 180-second timeout, one compiler, and 6500-MB cap were unchanged. This is a verification-provenance correction, not a mathematical counterexample or invalidation of kernel success.

The three sources now lower only these source-local settings to 200000/20000. No mathematical declaration or proof text is changed. Original bytes are preserved in *.before.txt and original receipts/logs in *.original-receipt.json/*.original-check.log, with exact old/new hashes in SOURCE_CHANGES.json. Reduced-cap rechecks now passed: FineLevelThreeScheme 17.78s, IntegralLevelThreeAlgebra 13.21s, IntegralUniversalCurve 32.93s; exact receipts are included with replacement sources. Prior published history is not erased.

Affected milestone prose: verification/restart3/MILESTONE385.md and MILESTONE386.md. New exact bounded rechecks supersede only the resource-bound description of the three restored dependencies, not the mathematical endpoints or scope limitations stated there.

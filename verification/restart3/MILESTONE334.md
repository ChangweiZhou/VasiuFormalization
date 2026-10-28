# M334 — Original finite-level Γ/adically quotiented complex and completed syzygy rows

For the ORIGINAL projective closed subscheme and every actual geometric
coefficient thickening X_n, Γ(X_n) is R-linearly equivalent to the zero-kernel
of the ORIGINAL quotient-Cech complex modulo a^(n+1). Its readback agrees
with the existing produced-image kernel comparison. Structural R-actions
are literal. No global flatness or supplied thickening ideal formula is used.
The full tower coherence is still being checked separately, not asserted here.

Both accepted actual finite homogeneous polynomial syzygy rows—kernel/free/
kernel and kernel/free/image—become native short exact sequences of completed
complexes. Uniform kernel strictness is produced via finite polynomial
syzygies; no Laurent term is assumed finite over R.

The SAME original initial row has a native completed-to-finite-level
short-complex evaluation map with literal quotient-coordinate readback.
The finite-level row is not assumed short exact. Native homology after
restriction of scalars from R/I^a is compared with restricted native homology,
including map naturality and the actual cycle-class square.

Focused Lean 4.28 checks: AdicGlobalSectionsKernelV2 17.33 s;
CompletedRowEvaluationV1 6.78 s; SyzygyCompletedShortExactV1 6.03 s;
RestrictedHomologyV2 5.23 s. Standard axioms only propext, Classical.choice,
Quot.sound. Fixed serial 180 s / 200000 heartbeats / 20000 synthesis heartbeats /
6500 MB. Successful exact bytes only; prior memory/timeout failures excluded.

Remaining: actual geometric tower coherence, coefficient-natural finite
coordinates/native free completion comparison, canonical original cohomology-
completion comparison, projective henselian effectivity, descended geometric
connectedness and unrestricted-source H0/Weierstrass. Completed SES alone
is not a cohomology-completion theorem. No global audit/build or CI pass.

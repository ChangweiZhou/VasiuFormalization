# Vasiu Integral Canonical Model Formalization

This Lean 4 project formalizes parts of Adrian Vasiu's integral canonical
model program and its Moonen-facing applications.

- Lean/Mathlib: `v4.28.0`
- Primary objective: one honest nondegenerate modular invocation of the
  corrected Va3 transfer spine
- Current roadmap: controlling checkpoint 2026-09-24 of
  [the roadmap](docs/VASIU_FULL_FORMALIZATION_ROADMAP.md), following the tiered repair
  plan of [the 2026-09-22 hostile audit](docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md)

## Status

```text
K-IMP   complete: conditional Va3 transfer implementation
K-CERT  open: source certification on actual objects
M0-T    open: translation-complete actual semantics
M1      open: honest modular invocation of actualTargetMSpine
```

The repository is `sorry`-free, but absence of proof holes does not imply that
the retained source theorems have been proved. Many older endpoints are typed
conditional implementations or blueprints.

The hostile reviews found foundational defects that change the active
dependency order. In particular, the public predicate called
`AffineGroupHopf.IsReductive` is only a weighted-root-generation condition and
does not imply reductivity, and the generic Shimura scheme remains supplied by
an unconstrained model-geometry boundary.

The modular branch now constructs the actual p-adic, away-from-p and full
finite-adelic levels for cover, adjoint and target and proves all nine are
compact open. It also constructs fixed `GL2`, `GL2 x G_m`, and represented
`PGL2` integral models, proves explicit integral and rational `PGL2` root
generation, and closes scheme-level fppf descent of smoothness.

`M1Production.modularHonestM1Witness` indexes the twelve proved modular
anti-vacuity clauses against the exact production objects. The remaining work
is not level topology or the now-proved fppf `GL2 -> PGL2` quotient theorem:
it is the source-faithful canonical-model path, a nonconstant tower, and
construction of the seventeen-field Va3 source package.

The audit of `4e159af` exposed an invalid special-pair/reciprocity contract.
Fixedness under a subgroup is not factorization of the represented Hodge
morphism through a torus. That contract must not be used as a canonical-model
specification. The exact centralizer Hodge lift, exclusion of identity/scalar
images, and the standard actual cocharacter coefficient field Q(i) are now
proved. The represented rank-two complex torus splitting and the positive
standard CM special-pair producer are now proved as well. The generic
arithmetic-to-geometric reciprocity convention adapter and descent of the
actual cocharacter to Q(i) are proved. The represented reflex norm and
specialization of the finite-level Artin theorem
remain open before the marked adelic comparison. The FLT donor contains the
required finite-abelian Artin theorem, but its large Lean-4.33 dependency
closure is not yet ported to this standalone Lean-4.28 repository.

The standalone FLT ports provide genuine supporting proofs, not a production
milestone. The period comparison is an additive point-group equivalence;
the marked moduli functor classifies coordinate Weierstrass data on rational
affine bases. Its identification with intrinsic elliptic families and their
geometric `[3]` kernel remains open. Progress remains **12/14 anti-vacuity
clauses and 0/17 modular Va3 source fields**, not a completion percentage.

The 2026-09-22 audit found that the M1 target itself was unsatisfiable by real
data: `TargetMConclusion` asserts the extension property of a finite-level model,
which fails for non-compact modular curves. The corrected target
`TargetMConclusionSourceFaithful` puts the extension property on the all-level
object; the spine's inputs still carry the finite-level predicate (Tier B of the
audit's plan).

Target M has not been reached. M1 is only a modular `A1` nonvacuity milestone;
it does not establish Vasiu's advertised `D_n^H`, `n >= 4`, theorem. No
current declaration constructs the modular Va3 source package and invokes
`actualTargetMSpine`.

## Current Documents

- [Project status](PROJECT_STATUS.md)
- [Current frontier](CURRENT_FRONTIER.md)
- [Authoritative roadmap](docs/VASIU_FULL_FORMALIZATION_ROADMAP.md)
- [Source ledger](docs/SOURCE_LEDGER.md)
- [Revision 5 hostile-audit reconciliation](docs/reports/HOSTILE_AUDIT_RECONCILIATION_REV5.md)

`TASK_STATE.md` is the short continuation ledger. Its pre-Revision-5 history is
archived under `docs/archive/`.

## Development Policy

- Formalize the shortest mathematical dependency to M1.
- Treat source packages as assumptions unless their mathematics is proved.
- Use narrow actual-object-indexed external theorems only where the cited
  source explicitly supplies them.
- Prototype in `/private/tmp` and use focused Lean checks.
- Do not run or recreate the retired global semantic audit/report subsystem.
- Do not count wrappers, regressions, generated reports or orphan theorem
  islands as M1 progress.

## Attribution

This project was edited in part by
[Aristotle](https://aristotle.harmonic.fun). To cite Aristotle in a GitHub
change, add:

```text
Co-authored-by: Aristotle (Harmonic) <aristotle@harmonic.fun>
```

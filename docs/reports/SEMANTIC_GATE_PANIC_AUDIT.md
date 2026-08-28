# Semantic gate panic audit

Date of measurement: 2026-08-08.

Status before this audit: **the gate counts were not authoritative** — the
semantic gate run emitted Lean metaprogram panics while `lake build` exited
`0`.

Status after the repair recorded here: **panic-free and fail-closed**.

---

## 1. Exact panic text

Reproduced with

```bash
lake build RequestProject.Audit.GateReport 2>&1 | tee /tmp/gate-report.log
rg -n 'PANIC|loose bvar|whnfEasyCases' /tmp/gate-report.log
```

The log contained (twice per full gate run, once as a Lake-attributed `info:`
line and once as raw stderr):

```text
info: RequestProject/Audit/GateReport.lean:268:0: PANIC at Lean.Meta.whnfEasyCases Lean.Meta.WHNF:381:22: loose bvar in expression
PANIC at Lean.Meta.whnfEasyCases Lean.Meta.WHNF:381:22: loose bvar in expression
```

with the backtrace

```text
lean_panic_fn
l_Lean_Meta_whnfEasyCases___at___00Lean_Meta_whnfImp_spec__2
...
l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux___redArg
l___private_Lean_Meta_Basic_0__Lean_Meta_isClassExpensive_x3f
l___private_Lean_Meta_Basic_0__Lean_Meta_withNewLocalInstancesImp___redArg
l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp_process___redArg
l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg
l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer
```

`lake build` nevertheless exited `0`: Lean's `panic!` prints to stderr, returns
the `Inhabited` default and lets elaboration continue.

## 2. Responsible gate

**Gate G5a** (`Moonenv.gateG5AuthoredModules` /
`Moonenv.authoredDiscardedEvidence`), *not* G11.

Determined by measurement rather than by assumption.  A temporary diagnostic
module was added which runs every entry of the runner table `Moonenv.gateRunners`
one at a time, printing a marker on stderr immediately before and after each
gate and flushing:

```lean
import RequestProject.Audit.GateReport
open Lean Elab Command Meta Moonenv

set_option maxHeartbeats 4000000 in
run_cmd liftTermElabM do
  let allModules := projectModules (← getEnv)
  for (ids, runner) in gateRunners coreModules allModules do
    IO.eprintln s!"PROBE-BEGIN gate {ids}"
    (← IO.getStderr).flush
    let fs ← runner
    IO.eprintln s!"PROBE-END gate {ids} findings={fs.size}"
    (← IO.getStderr).flush
```

The observed interleaving was

```text
PROBE-BEGIN gate [G5a]
PANIC at Lean.Meta.whnfEasyCases Lean.Meta.WHNF:381:22: loose bvar in expression
...
PROBE-END gate [G5a] findings=53
```

with `PROBE-BEGIN/END gate [G11] findings=0` and every other gate marker
panic-free.  G11 was in fact cleared by inspection as well: it performs no
`MetaM` operation on an expression (its only `MetaM` call is
`Lean.Meta.getMatcherInfo?`, an `Environment` lookup on a constant *name*), and
its motive/branch analysis uses only `Expr.hasLooseBVar` and
`Expr.lowerLooseBVars`.

## 3. Exact Meta operation

`Lean.Meta.inferType`, called in `authoredDiscardedEvidence` on the bound value
`v` of a candidate `let`/`have` binder:

```lean
let some t ← (try pure (some (← inferType v)) catch _ => pure none) | return #[]
```

The traversal recursed into `.lam`/`.forallE`/`.letE` bodies **without opening
the binders**, so `v` regularly contained loose bound variables.
`inferType` then reached `lambdaTelescope → isClassExpensive? →
forallTelescopeReducing → whnf`, and `whnfEasyCases` panics on a loose bvar.

The `try … catch` was ineffective: a panic is not an exception.

## 4. Responsible declarations

A purely syntactic scan (no `MetaM` call at all) over every project module
listed the candidate binders the old traversal would have typed while open:

* **69 declarations** contained at least one such candidate;
* **12 673** candidate binder occurrences in total.

Most of them are index/data binders (`i`, `j`, `p`, …) inside compiler-generated
declarations (`…mk.injEq`, `…noConfusion`, `…casesOn`, `…_sizeOf_1`,
`…_proof_1_24`), for which `inferType` merely raised a catchable error.  Only a
small number reached `whnf` on the loose bvar itself, which is why the full run
showed exactly two panics rather than thousands.

Representative responsible declarations (first entries of the scan):

```text
RequestProject.Concrete.GoodLattice :: VasiuICM.span_coe_prod_eq_top :: [hP]
RequestProject.Conditional.CompletedAdjacentAlternative ::
  VasiuICM.Conditional.nonidentity_actsBySwap_under_selectedProductEquiv :: [this]
RequestProject.Conditional.SelectedFactorMaps ::
  VasiuICM.Conditional.selectedFactorMap_section_compatible :: [i, i, i, i, i, i]
RequestProject.Conditional.RelativeAdjacentBridge ::
  …RelativeAdjacentStandardData.mk.injEq :: [j × 25]
RequestProject.Conditional.RelativeSelectedEquivalence ::
  …nextSelectedToRelativeSelected_comp_projection._proof_1_24 :: [j × ~300]
RequestProject.Verified.IntegralExtension ::
  VasiuICM.Verified.integral_algHom_to_fractionRing_factors :: [this, this, this]
RequestProject.Verified.FactorialUnitBinomial ::
  VasiuICM.truncatedExp_coefficient_convolution :: [bij, hmul]
```

## 5. Determinism

Deterministic.  Three consecutive full runs of the unrepaired gate suite
(`lake build RequestProject.Audit.GateReport`, and twice through the
gate-by-gate diagnostic) each produced exactly two `PANIC at
Lean.Meta.whnfEasyCases … loose bvar in expression` lines, always inside the
`G5a` window, with `lake` exiting `0` every time.

## 6. Repair

### 6.1 Gate G5a is now total

`RequestProject/Audit/EnvironmentGates.lean`:

* new `Moonenv.PendingBinder` — a binder the traversal has descended under but
  not yet materialised (name, binder info, type relative to the earlier
  entries, and the value of a `let`);
* new `Moonenv.withPendingTelescope` — materialises a pending telescope with
  the proper Lean APIs (`withLocalDecl` / `withLetDecl`), instantiating each
  type and `let` value with the local constants of the earlier entries, so the
  local context is preserved and nothing open is ever handed to Lean;
* new `Moonenv.propTypeOf?` — the only place where a type is computed.  A
  closed value is typed directly; an open value is typed inside the
  materialised telescope after `instantiateRev`, and the resulting type is
  `abstract`ed again so the deduplication fingerprint stays independent of the
  generated local constants;
* `Expr.hasLooseBVars` is checked immediately before *every* `MetaM` call as a
  hard safety net: anything still open is skipped (documented incompleteness)
  instead of panicking;
* `authoredDiscardedEvidence` now threads the pending telescope through
  `.lam`, `.forallE` and `.letE`.

The gate may therefore be incomplete; it is no longer partial.

### 6.2 Gate G11 is documented as syntactic

G11's section documentation now states explicitly that it performs no `MetaM`
operation on an expression, and that `caseAnalysisOf?` only ever inspects an
application whose head is a constant.

### 6.3 Panic-regression fixtures

`RequestProject/Audit/GateTests.lean` gained a panic-regression section:
an indexed inductive family (`IndexedLadder`) with a recursor carrying an
index, a definition compiled from matches with inaccessible patterns
(`ladderHeight`), an induction with a dependent motive (`ladderHeight_le`), a
nested match with branch-local equalities (`nestedMatchDiscardedEvidence`), a
dependent-motive definition (`dependentMotiveFixture`), and authored evidence
discarded underneath all of them.  A harness runs both `Expr`-walking gates
over every fixture and additionally requires that

* the authored binder `hUnderBinder`, whose value mentions an enclosing binder,
  is still reported by G5a (this is the case the old traversal could not type);
* the decorative case split of `decorativeThreeWaySplit` is still reported by
  G11, and the load-bearing split of `branchEvidenceUsedInOneBranch` is still
  not reported.

### 6.4 The shell runner fails closed

`scripts/run_semantic_gates.sh` no longer trusts Lake's exit code.  After the
build step it scans `AUDIT/build.log` for

```text
PANIC at
loose bvar in expression
lean_panic_fn
```

and, on any match, prints `semantic gate runner PANIC detected`, marks the
reports as not authoritative and sets `status=1`.  The condition is also
recorded in the G10 (reproducibility) section of
`SEMANTIC_GATE_SPECIFICATION.md`.

## 7. Effect on the counts

Measured with the repaired, panic-free runner (see
`AUDIT/gate_report.md` for the generated report):

| gate | last committed panicking run | panic-free run |
| --- | --- | --- |
| G0 | 0 / 0 / 15 | 0 / 0 / 15 |
| G1 | 0 / 0 / 16 | 0 / 0 / 16 |
| G2 | 0 / 0 / 8 | 0 / 0 / 8 |
| G3 | 0 / 0 / 56 | 0 / 0 / 56 |
| G4 | 0 / 0 / 0 | 0 / 0 / 0 |
| G5 | 0 / 0 / 0 | 0 / 0 / 0 |
| **G5a** | **0 / 60 / 0** | **0 / 70 / 0** |
| G6 | 0 / 0 / 0 | 0 / 0 / 0 |
| G7 | 0 / 0 / 0 | 0 / 0 / 0 |
| G8 | 0 / 0 / 7 | 0 / 0 / 7 |
| G9 | 0 / 0 / 10 | 0 / 0 / 10 |
| G10 | 0 / 0 / 0 | 0 / 0 / 0 |
| G11 | 0 / 0 / 0 | 0 / 0 / 0 |
| total | 0 / 60 / 112 | 0 / 70 / 112 |

(err / warn / info.)  Violations remain `0`.

The change is entirely in G5a, and it is not a single monotone addition.
Comparing the two reports class by class:

* **7 classes disappear** — `BasedSl2StringData.E_pow_basis_eq_zero_iff` (`hdim`),
  `BasedSl2StringData.ker_E_pow` (`hn_lt`),
  `BasedSl2StringData.positionSubmodule_eq_span_singleton` (`hge`, and two
  classes named `this`), `BasedSl2StringData.sl2String_positionDecomposition`
  (`sum_basis`), `Conditional.factorIndexAction_isPretransitive` (`he_def`);
* **6 classes appear** — `ker_E_pow` (`hir`), `ker_F_pow` (`hi_ge`),
  `BoundedMatrixPolynomialFamily.bounded_additive_coeff_eq_truncatedExp_coeff`
  (`hm1fact`), `PLieRecoverableTorusData.jointProjector_sum_eq_one` (`hpair`,
  `hpair_t`), `factorialInverseCoefficient_mul_factorial` (`h`);
* **one binder splits** — `BasedSl2StringSumData.positionSubmodule_eq_span_singleton`
  (`h1`) goes from 1 to 12 classes, the elaborator's twelve instantiations of
  one authored `have` now each carrying a well-defined type.

Net `60 → 70`.  All of this is the direct consequence of the values now being
typed in the correct local context instead of being dropped by a failing or
panicking `inferType`.

### The panicking runs were not even stable

The gate-by-gate diagnostic of §2, run over the *unrepaired* detector on the
same commit, reported `G5a findings=53`, whereas the committed report of the
same code and the same repository records `60`.  A run in which a Meta routine
panics and returns a default value can therefore differ from another run of the
same code: one more reason no count from such a run may be quoted.

The G5a number continues to be a count of **deduplicated authored-binder
classes**, a conservative proxy for the number of source sites, not an exact
source-site count.

## 8. Diagnostic module

The gate-by-gate diagnostic quoted in §2 was temporary and has been removed
from the repository so that it does not lengthen every build; its source is
reproduced above in full, and re-adding it as
`RequestProject/Audit/GatePanicProbe.lean` reproduces the measurement.

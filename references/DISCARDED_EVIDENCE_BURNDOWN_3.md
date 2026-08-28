# Discarded-evidence burn-down, round 3

Date: 2026-08-08.  Detector: Gate **G5a**, current (panic-free, telescoping /
loose-bvar-safe) version.  Runner: `./scripts/run_semantic_gates.sh`, exit `0`,
panic scan of `AUDIT/build.log` empty on every measurement quoted here.

## 1. Baseline

The baseline was re-measured *after* the cluster-3 architecture inversion, not
assumed from `PANIC_FREE_GATE_BASELINE_41.md`.  Cluster 3 changed the elaborated
proof terms of both models, so a fresh measurement was required.  It came out at
exactly the frozen value:

```text
post-cluster-3 panic-free report: 0 violations, 41 warnings, 112 informational
```

so the round-3 start is **41**.

## 2. What a G5a warning is (unchanged caveat)

One warning is one *deduplicated authored-binder class*: a user-written binder
whose bound value is a proof that the elaborated body never uses, keyed by
`(declaration, binder, fingerprint of value and type)`.  It is a conservative
proxy for source sites — one authored `have` can produce several classes, and an
inlined `have` produces none.  The numbers below are therefore reported twice:
as gate classes, and separately as authored source lines.

## 3. Method

Every warning was classified into one of the four required buckets before any
edit:

| bucket | meaning |
| --- | --- |
| real decorative evidence | an authored `have`/`set … with h`/`⟨_, by have …⟩` whose value the following tactic genuinely does not consume |
| elaborator duplication | one authored fragment reported as several classes |
| gate false positive | the binder *is* used in the source, but the elaborated term the gate sees does not mention it |
| source proof structure intentionally needed | the binder looks unused but removing it breaks the proof |

No auto-generated `_proof_*` declaration was edited directly.  Two of the
reported classes lived in `_proof_*` declarations
(`ChevalleyRootHomomorphismFormulaData.terminalAdjacentData._proof_10`,
`finiteOrthogonalIdempotentDecomposition._proof_11`); in both cases the
corresponding *authored* source line was located and repaired, and the
`_proof_*` class disappeared as a consequence.

## 4. Clusters treated

The round-2 report noted that no single family dominates the remainder, so
several small genuine clusters were taken, led by the three families named in
the plan.

| file | site(s) removed | classification |
| --- | --- | --- |
| `Verified/CommutingPolynomialProjectors.lean` (`polynomialAtEnd_commute_of_commute`) | `hc1`, `hc`, `a`, `b` | real decorative: `hc1` is an unused instance restatement; `hc` is the unused mirror of `hc'`; `a`, `b` are the unused mirrors of `c`, `d` |
| `Verified/FactorialUnitBinomial.lean` | `h` in `factorialInverseCoefficient_mul_factorial`; the 15-line `bij : Function.Bijective …` block and the `iff_eq` it consumed; `hmul` | real decorative: the final proof uses `Finset.sum_bij` directly, so the hand-built bijection was dead; `hmul` is the unused mirror of `hinv_mul` |
| `Verified/TruncatedExponential.lean` (`truncatedExp_nilpotent_convolution`) | `hm'`, `hmn` | real decorative: both are restatements that the following `omega` derives from the hypotheses already in context |
| `Verified/TruncatedExponentialBaseChange.lean` (`baseChange_truncatedExp`) | `eq1`; then the `set n := a.val with hn` naming equation | real decorative: `eq1` is a verbatim duplicate of `step1`; `hn` became dead once `eq1` was gone |
| `Conditional/IntegralChevalleyRootStrings.lean` | `hdeg`, `h_lt` (`…_degree_lt`); `h_qi_len`, `h_rj_lt` and its inner `have := Fin.is_lt rj.snd`, and the inner `have := Fin.is_lt qi.snd` (`…_coeff_one`); the `by have := U.positiveLength; omega` inside `terminalAdjacentData` | real decorative: `hdeg` is a `rfl` restatement, the others are duplicated bounds that the ambient `omega` already has |
| `Verified/SeparatedSpectrumProjectors.lean` | `h_eval`, `h_ringHom_eq` | real decorative: `h_eval'` repeats `h_eval` verbatim |
| `Verified/BoundedAdditiveMatrixFamily.lean` | `hb_mem`, `hm1fact`, then the cascade `hm_lt` | real decorative |
| `Verified/Sl2StringPositionRecovery.lean` | `hir` (`ker_E_pow`), one `hi_ge` (`ker_F_pow`) | real decorative |
| `Conditional/EndLieTraceKillingData.lean` | `key_U` | real decorative: `rfl` mirror of `key_T`, never rewritten with |
| `Conditional/PolynomiallyRepresentedRootFamily.lean` | `hxlt` | real decorative |
| `Conditional/PLieRecoverableTorus.lean` | `hpair_t`, `hpair`, `proj_eq` | real decorative |
| `Conditional/ElementaryPLieRecoverable.lean` | `hunit_spec`, then the cascade `hunit`, then the cascade `hij` | real decorative |
| `Conditional/StandardSl2RepresentationBound.lean` | `hp` | real decorative |
| `Verified/IntegralExtension.lean` | three anonymous `have := hf …` | real decorative |
| `Verified/StageBaseAlgebra.lean` | `have := smul_comm g a 1` and the `at this` of the following `simp` | real decorative |
| `Conditional/SimultaneousAdjacentBaseChange.lean` | `set … with hN` | real decorative |
| `Verified/RestrictedPurity.lean` | `hfree` | real decorative (the `Module.Flat` instance is found by another route) |
| `Conditional/SourceDerivedCompletedLocalTheorem.lean` | `hzero` | real decorative |
| `Verified/FiniteOrthogonalIdempotents.lean` | `hfi` | real decorative |

### Classified, not deleted

| declaration | class | verdict |
| --- | --- | --- |
| `HodgeTwoTierTensorComparison.toHodgeMixedTensorActionComparison` | `hLie` | **gate false positive.**  `hLie` is used in the source, as `hLie.symm ▸ targetPackage`; the elaborated `▸` motive inlines the value, leaving a `let` the gate sees as unused.  Nothing to repair. |
| `HodgeSeparatedTensorComparison.toHodgeMixedTensorActionComparison` | `hLie` | same |
| `Conditional.nonidentity_actsBySwap_under_selectedProductEquiv` | `this` | **source proof structure intentionally needed.**  The class is the first of two identically named `hq_sq` hypotheses; the second shadows it, so it is reported anonymously.  It is nonetheless load-bearing: removing it makes the following `grind` fail (`Tactic 'assumption' failed`), which was checked by an actual removal-and-rebuild experiment and then reverted. |

## 5. Metric

```text
start                                   = 41
real source sites repaired              = 43 authored binders in 19 files
                                          (more than the 38 classes closed: some
                                           removed binders were not themselves
                                           reported, e.g. `iff_eq`, and three
                                           were cascades — see below)
new warnings introduced (all cascades)  = 4  (`hn`, `hm_lt`, `hunit`, `hij`,
                                           each revealed when its only consumer
                                           was removed; all four were then
                                           closed in the same round)
detector duplications / false positives
  classified rather than deleted        = 2  (the two `hLie`)
source structure intentionally needed   = 1  (the shadowed `hq_sq`)
end                                     = 3
net closure                             = 38
```

Separately, and deliberately **not** equated with the gate figure: `7`
insertions and `82` deletions across the 19 non-architecture Lean files touched
in this round.  No mathematics was added or removed; every edit deletes a
binder whose value the proof does not consume, or rewrites a `set … with h` /
`simp … at this` that named an unused equation.

The three residual classes are exactly the three that a burn-down *should not*
close: two are artefacts of how the elaborator represents a genuine use, and one
is a load-bearing hypothesis whose removal was tried and reverted.

## 6. Verification

```text
lake build                                              Build completed successfully (8306 jobs)
./scripts/run_semantic_gates.sh                         exit 0
  gates: PASS
  semantic gate regression suite: 30 expectations met
  semantic gates: 0 violations, 115 findings
  no Lean metaprogram panic in AUDIT/build.log
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log  no matches
AUDIT/gate_report.md §2                                 0 violations, 3 warnings, 112 informational
```

## 7. Effect on the status documents

The live G5a count in `PROJECT_STATUS.md`, `README.md` and
`PANIC_FREE_GATE_BASELINE_41.md` is updated from `41` to `3`.  The historical
sequence is extended, not rewritten:

```text
45  = pre-self-audit historical count;
59  = immediate post-self-audit count;
60  = later pre-panic-fix count;
70  = first authoritative panic-free G5a baseline;
41  = post-burn-down-2 panic-free count;
 3  = post-burn-down-3 panic-free count.
```

Target H is still **open**: 3 warning-severity classes remain, and the ones that
remain are precisely the ones a metric-chasing edit would have to distort a
proof to remove.

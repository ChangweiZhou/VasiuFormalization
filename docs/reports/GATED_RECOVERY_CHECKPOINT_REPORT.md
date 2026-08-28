# Gated-recovery checkpoint report

This file records the reproducible checkpoint produced after the gated-recovery
timeout.  It is a *state* report, not a status claim; the authoritative status
document is `PROJECT_STATUS.md`.

```text
The Moonen layer remains a compiled blueprint.
The trivial model demonstrates semantic trivializability of the abstract layer.
The toy model demonstrates only that the framework can express nontrivial
predicates.
No intended Shimura-theoretic semantic instance has been constructed.
```

---

## 1. Reconstructed repository state

### 1.1 Commit history as found

```text
$ git log -8 --oneline
980f6f7 Initial commit

$ git status --short
(clean)

$ git diff --stat
(empty)
```

The entire previous gated-recovery run had been squashed into the single commit
`980f6f7`.  There was therefore **no uncommitted work** to recover, and — this
is the important consequence — **no earlier committed green state to roll back
to**: the committed tree itself did not build.

Because the working tree was clean, the diffs requested for
`RequestProject/Audit`, `RequestProject/Concrete`,
`RequestProject/Conditional/HodgeCoverTheory.lean` and
`RequestProject/Conditional/GoodHodgeCoverData.lean` were all empty.  The state
of the half-finished work had to be reconstructed from the *build*, not from
git.

### 1.2 Committed files from the previous gated-recovery run

Present at `980f6f7`:

| file | role |
| --- | --- |
| `RequestProject/Audit/Attributes.lean` | gate attributes |
| `RequestProject/Audit/Registry.lean` | endpoint registry / classifications |
| `RequestProject/Audit/EnvironmentGates.lean` | the eleven `Environment`/`Expr` gates |
| `RequestProject/Audit/GateTests.lean` | gate regression suite |
| `RequestProject/Audit/GateReport.lean` | gate runner, writes `AUDIT/*` |
| `RequestProject/Audit/TrivialMoonenModel.lean` | trivial-model certificate |
| `RequestProject/Audit/TrivialAE3Model.lean` | trivial model of the AE.3 signatures |
| `RequestProject/Audit/Claim592Erasure.lean` | Claim 5.9.2 evidence-erasure audit |
| `RequestProject/Audit/NontrivialToyModel.lean` | nontrivial toy model |
| `RequestProject/Concrete/GroupLatticeSemantics.lean` | provisional proxy semantics |
| `scripts/run_semantic_gates.sh` | CI entry point |
| `SEMANTIC_GATE_SPECIFICATION.md` | gate specification |

### 1.3 Uncommitted files

None.

### 1.4 Which modules actually compiled after their latest edit

`lake build` at `980f6f7` reported:

```text
Some required targets logged failures:
- RequestProject.Audit.NontrivialToyModel
- RequestProject.Conditional.GoodHodgeCoverClassicalCases
error: build failed
```

| module | state at `980f6f7` |
| --- | --- |
| `RequestProject.Audit.Attributes` | compiled |
| `RequestProject.Audit.Registry` | compiled |
| `RequestProject.Audit.EnvironmentGates` | compiled |
| `RequestProject.Concrete.GroupLatticeSemantics` | compiled |
| `RequestProject.Conditional.HodgeCoverTheory` | compiled (in its *edited*, inverted form) |
| `RequestProject.Conditional.GoodHodgeCoverData` | compiled (in its *edited*, inverted form) |
| `RequestProject.Conditional.GoodHodgeCoverClassicalCases` | **failed** — 16 errors |
| `RequestProject.Audit.NontrivialToyModel` | **failed** — 16 errors |
| `RequestProject.Audit.TrivialMoonenModel` | **never reached** (dependency failure) |
| `RequestProject.Audit.TrivialAE3Model` | **never reached** (dependency failure) |
| `RequestProject.Audit.Claim592Erasure` | **never reached** (dependency failure) |
| `RequestProject.Audit.GateTests` | **never reached** (dependency failure) |
| `RequestProject.Audit.GateReport` | **never reached** (dependency failure) |

### 1.5 Modules whose last successful build predated their latest edit

`RequestProject.Audit.TrivialMoonenModel`, `RequestProject.Audit.TrivialAE3Model`,
`RequestProject.Audit.Claim592Erasure`, `RequestProject.Audit.GateTests` and
`RequestProject.Audit.GateReport` were *reported* by the previous run as
working, but they sit downstream of the two failing modules and could not be
elaborated at `980f6f7`.  Their validity was therefore **not** inferred from the
earlier build; every one of them has now been rebuilt from scratch (§6).

### 1.6 Diagnosis

The previous run had begun a *global* architecture inversion: the semantic
fields `IsIsogeny`, `IsPerfectAlternating`, `IsGoodLatticeAt`,
`IsGoodEmbeddingAt`, `IsCentralExtension` and the stability fields
`goodLattice_prod`, `goodEmbedding_comp_equiv`, `goodEmbedding_prod` had been
deleted from `VasiuICM.HodgeCoverTheory` and replaced by the global proxy
definitions of `RequestProject/Concrete/GroupLatticeSemantics.lean`, but only
two of the downstream files had been migrated.  This is exactly the
half-finished inversion the checkpoint is required to remove.

---

## 2. Gate framework (preserved and stabilized)

All five gate modules build:

```text
$ lake build RequestProject.Audit.GateTests
OK
$ lake build RequestProject.Audit.GateReport
OK
$ ./scripts/run_semantic_gates.sh
== Gate G10: reproducibility artefacts ==
  ok      lake-manifest.json
  ok      lean-toolchain
  ok      lakefile.toml
  ok      scripts/run_semantic_gates.sh
  ok      SEMANTIC_GATE_SPECIFICATION.md
  toolchain: leanprover/lean4:v4.28.0
== Exact source scan ==
  written to AUDIT/source_scan.txt
== Forcing re-elaboration of the audit modules ==
== Building the project, the gate regression suite and the gate report ==
  gates: PASS
info: RequestProject/Audit/GateTests.lean:198:0: semantic gate regression suite: 21 expectations met
info: RequestProject/Audit/GateReport.lean:24:0: semantic gates: 0 violations, 105 findings recorded in AUDIT/gate_report.md
== Reports ==
  ok      AUDIT/gate_report.md
  ok      AUDIT/gate_report.json
  ok      AUDIT/axiom_report.md
  ok      AUDIT/source_scan.txt

exit status 0
```

The script's shell bit was not set in the committed tree (`Permission denied`);
it is now executable.

`AUDIT/gate_report.md` has been restructured so that it reports two clearly
separated things:

1. **gate implementation status** — a per-gate table of what each of G0–G10
   checks and how it is implemented;
2. **current repository violation count** — the error/warning/informational
   counts that those implemented checks currently raise.

Present values:

| gate | checks | implementation | findings now (err / warn / info) |
| --- | --- | --- | --- |
| G0 | every registered public endpoint carries a classification | implemented (Environment) | 0 / 0 / 15 |
| G1 | endpoints quantified over a semantic signature may not exceed `blueprint` | implemented (Environment) | 0 / 0 / 16 |
| G2 | registered trivial-model certificates are honoured | implemented (Environment) | 0 / 0 / 0 |
| G3 | named semantic predicates may not be structure parameters | implemented (Expr, informational severity) | 0 / 0 / 57 |
| G4 | no endpoint may consume a hypothesis equivalent to its conclusion | implemented (Environment) | 0 / 0 / 0 |
| G5 | no discarded computations / evidence-erasing binders | implemented (Expr) | 0 / 0 / 0 |
| G6 | case splits must be load-bearing | implemented (Expr) | 0 / 0 / 0 |
| G7 | suppressions must be justified | implemented (Environment) | 0 / 0 / 0 |
| G8 | toy instances may never upgrade an endpoint | implemented (Environment) | 0 / 0 / 7 |
| G9 | every endpoint records its source location and transcription status | implemented (Environment) | 0 / 0 / 10 |
| G10 | axiom hygiene and reproducibility artefacts | implemented (Environment + shell) | 0 / 0 / 0 |

Note that the 57 G3 findings are *informational*, and they went **up** as a
direct result of the rollback in §5: reinstating the caller-selected semantic
fields reinstates the corresponding G3 findings.  That is the honest reading —
those fields really are caller-selected again — and it is exactly the defect
that a later, source-audited, one-cluster-at-a-time inversion is meant to
remove.  No attempt was made in this round to drive any violation class to
zero.

---

## 3. Trivial-model certificate

```text
$ lake build RequestProject.Audit.TrivialMoonenModel   OK
$ lake build RequestProject.Audit.TrivialAE3Model      OK
$ lake build RequestProject.Audit.Claim592Erasure      OK
```

Required content, all present in `RequestProject/Audit/TrivialMoonenModel.lean`
(namespace `Moonenv.TrivialModel`):

| name | meaning |
| --- | --- |
| `trivialHodgeCoverTheory` | the all-`PUnit`/all-`True` interpretation of `VasiuICM.HodgeCoverTheory` |
| `trivialGoodHodgeCover` | the good Hodge cover produced by the public Claim 5.9.5 endpoint in that interpretation |
| `trivialPreabelianSourceData` | the trivial interpretation of the residual preabelian signature |
| `trivial_preabelian_endpoint` | the certificate itself |

`trivial_preabelian_endpoint` invokes the **existing public** endpoint
`VasiuICM.preabelian_integralCanonicalModel_corrected_p_ge_5`; it is not a
re-proof.

The endpoint-conclusion reduction is preserved and is now also stated against
the canonical name:

```lean
theorem trivial_preabelian_endpoint_conclusion :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelianSourceData ↔
      (5 ≤ 5 ∧ True ∧ True ∧ True ∧ True) := Iff.rfl
```

so under this interpretation the endpoint's conclusion is the prime inequality
`5 ≤ 5` together with four trivial propositions.

### Claim 5.9.2

`RequestProject/Audit/Claim592Erasure.lean` preserves:

* `claim592_erased` — the case-split-free proof of the same statement;
* `claim592_erasure_agrees` — the two statements coincide (`Iff.rfl`);
* `claim592_load_bearing_field` — the field that **is** still used.

The removable object is the *explicit top-level three-way case split*.  It is
**not** claimed that every AE.3 input is unused.  The lower-level generic
compatibility field that remains used is

```lean
VasiuICM.AE3CorrectedOverlapEvidence.compatible
```

which occurs inside the *statement*: `AE3CorrectedReductiveClosure D C` is
defined in terms of it.  `AUDIT/claim592_erasure.md` lists, per declaration, the
`VasiuICM` constants each elaborated proof actually uses.

---

## 4. Nontrivial toy model

```text
$ lake build RequestProject.Audit.NontrivialToyModel   OK
```

`RequestProject/Audit/NontrivialToyModel.lean` contains no `sorry`.  Its module
docstring, and the README, both carry

```text
TOY MODEL — NOT A SHIMURA-THEORETIC INSTANTIATION.
```

Witnesses proved:

| kind | theorem | content |
| --- | --- | --- |
| positive (perfect/alternating) | `toySymplectic_isPerfect` | the standard rank-two symplectic form `x₀y₁ − x₁y₀` on `ℤ²` is alternating and unimodular |
| negative | `toyDoubledSymplectic_not_perfect` | its double is alternating but **not** perfect over `ℤ` (every value of its pairing map is even) |
| positive (good lattice) | `top_isGoodLatticeAt` | the full lattice is good at every prime |
| negative | `span_five_not_isGoodLatticeAt` | `5ℤ ⊆ ℤ` is **not** good at `5` |
| explicit nontriviality | `span_five_isGoodLatticeAt_three` | the *same* lattice **is** good at `3`, so the predicate genuinely depends on the prime |
| positive / negative (central extension) | `toyCentralExtension_positive` / `toyCentralExtension_negative` | `S₃ ↠ S₃/Z(S₃)` is a central extension; `S₃ → 1` is not |
| positive / negative (isogeny) | `toyIsogeny_positive` / `toyIsogeny_negative` | `S₃ ↠ S₃/Z(S₃)` is an isogeny; `ℤ → 1` is not |

The four separation theorems `toy_exists_bad_lattice`,
`toy_centralExtension_separates`, `toy_isogeny_separates`,
`toy_perfectAlternating_separates` state these against the toy interpretation
itself, so no predicate of the model is constantly `True`.

Every declaration is tagged `@[moonenv_toy_instance]`, and Gate G0 forbids a toy
instance from also being a registered public endpoint.  The toy model therefore
cannot upgrade a Moonen endpoint from blueprint status; the seven G8/G0 toy
findings in the gate report record exactly this.

---

## 5. Quarantine of the provisional proxy semantics

`RequestProject/Concrete/GroupLatticeSemantics.lean` did define
`IsGoodLatticeAt` as `p`-saturation and `IsIsogeny` as a surjective abstract
group homomorphism with finite kernel.  The **preferred** remedy was applied:

* the file was renamed (`git mv`) to
  `RequestProject/Concrete/ToyGroupLatticeSemantics.lean`;
* every definition was renamed with a `Toy` prefix — `ToyIsPerfectAlternating`,
  `ToyIsGoodLatticeAt`, `ToyIsGoodEmbeddingAt`, `ToyIsCentralExtension`,
  `ToyIsIsogeny`, and the stability theorems `toyIsGoodLatticeAt_prod`,
  `toyIsGoodEmbeddingAt_comp_equiv`, `toyIsGoodEmbeddingAt_prod`;
* the module docstring carries the warning

  ```text
  These are provisional proxy semantics for the toy-model audit only.
  They are not asserted to be Vasiu's exact Shimura-theoretic definitions.
  ```

  together with a per-notion note on *why* each is only a proxy;
* the duplicate copies of these definitions inside
  `RequestProject/Audit/NontrivialToyModel.lean` were removed; the toy model now
  imports the single quarantined copy.

`RequestProject/Conditional/HodgeCoverTheory.lean` does **not** import that
file.

One genuinely non-proxy definition was factored out so that the blueprint layer
need not depend on the quarantined module:
`RequestProject/Concrete/AlternatingPairing.lean` contains only
`VasiuICM.alternatingPairingMap`, the ordinary map `x ↦ b x` from a module into
its `ℤ`-linear dual.  This carries no Shimura-theoretic content and is not a
semantic proxy.

Dependency direction is therefore:

```text
Mathlib
  → RequestProject.Concrete.AlternatingPairing
      → RequestProject.Conditional.HodgeCoverTheory        (blueprint signature)
      → RequestProject.Concrete.ToyGroupLatticeSemantics   (toy proxies)
          → RequestProject.Audit.NontrivialToyModel        (toy audit only)
```

No blueprint module depends on a toy proxy.

---

## 6. Rollback of the half-finished Hodge-cover inversion

Since `980f6f7` was itself red, "revert to the last committed green state" could
not be executed literally.  The equivalent was performed by hand: the two edited
files were restored to the pre-inversion architecture that all other files in
the repository still expected.

`RequestProject/Conditional/HodgeCoverTheory.lean`:

* the import of the proxy-semantics module was replaced by the import of
  `RequestProject.Concrete.AlternatingPairing`;
* the fields `IsIsogeny`, `IsPerfectAlternating`, `IsGoodLatticeAt`,
  `IsGoodEmbeddingAt`, `IsCentralExtension` were reinstated on
  `VasiuICM.HodgeCoverTheory`, as were the stability fields
  `goodLattice_prod`, `goodEmbedding_comp_equiv`, `goodEmbedding_prod`;
* the fields `perfectAlternating_semantic` and `goodEmbeddingAtP` were
  reinstated on `VasiuICM.GoodHodgeCoverData`, and `derivedIsogeny_spec`,
  `goodLatticeAtP`, `centralExtension_spec` again refer to `T.…`;
* the two theorems the inversion had introduced
  (`GoodHodgeCoverData.isPerfectAlternating`,
  `GoodHodgeCoverData.goodEmbeddingAtP`) were removed with them.

`RequestProject/Conditional/GoodHodgeCoverData.lean`:

* `ProductReflexAndIsogenyTheorem` again uses `T.IsIsogeny` and
  `T.IsCentralExtension`, and its `perfectAlternating_prod` field was
  reinstated (`directSumAlternatingForm` was moved above the structure so that
  the field can mention it);
* `goodHodgeCover_product` again obtains product goodness from the ambient
  theory's stability fields `T.goodLattice_prod`, `T.goodEmbedding_prod`,
  `T.goodEmbedding_comp_equiv` rather than from the proxy theorems.

No downstream file was migrated: `GoodHodgeCoverClassicalCases`,
`GoodHodgeCoverFiniteProduct`, `PreabelianCorrectedPassage`,
`MoonenGoodHodgeCover*Core`, `TrivialMoonenModel` and `NontrivialToyModel` are
unchanged in this respect and compile against the restored signature.  No
half-finished inversion remains in the tree.

The architecture inversion itself is *not* abandoned — it is deferred until the
notion being moved has been checked against Vasiu's source definition, and is to
be done one cluster at a time.

---

## 7. Verification (exact outputs)

### 7.1 Module builds

```text
$ lake build RequestProject.Audit.GateTests            OK
$ lake build RequestProject.Audit.TrivialMoonenModel   OK
$ lake build RequestProject.Audit.TrivialAE3Model      OK
$ lake build RequestProject.Audit.Claim592Erasure      OK
$ lake build RequestProject.Audit.NontrivialToyModel   OK
```

### 7.2 Gate suite

```text
$ ./scripts/run_semantic_gates.sh
  gates: PASS
info: RequestProject/Audit/GateTests.lean:198:0: semantic gate regression suite: 21 expectations met
info: RequestProject/Audit/GateReport.lean:24:0: semantic gates: 0 violations, 105 findings recorded in AUDIT/gate_report.md
exit status 0
```

### 7.3 Full build

```text
$ lake build
info: RequestProject/Audit/GateReport.lean:24:0: semantic gates: 0 violations, 105 findings recorded in AUDIT/gate_report.md
Build completed successfully (8301 jobs).
```

### 7.4 Source scans

```text
$ rg -n --glob '*.lean' '\bsorry\b|\badmit\b|^axiom\b|unsafe|implemented_by' \
    RequestProject --glob '!Scratch/**'
RequestProject/Foundations/NoetherianTopology.lean:22:## Contents (no `sorry`, no new axioms)
RequestProject/Examples.lean:12:Nothing here is `sorry`; every example is a checked Lean term.
RequestProject/Conditional/CompletedRawTerminalComparison.lean:23:no longer a `sorry`/blocker.  It is `EtaleAwayFromUniformizer.baseChange` in
RequestProject/Conditional/CompletedRawTerminalComparison.lean:25:commutes with tensor base change").  This file is fully `sorry`-free and stores
RequestProject/Verified/LocalKummerPresentation.lean:21:## What is defined and proved here (no `sorry`, no new axioms)
RequestProject/Verified/GaloisPropagation.lean:13:Everything here is genuine verified mathematics (no `sorry`, no new axioms); it
RequestProject/Verified/AffineEtaleLocus.lean:10:## What is defined and proved here (no `sorry`, no new axioms)
```

All seven matches are prose inside module docstrings.  There is no `sorry`,
`admit`, `axiom`, `unsafe` declaration or `implemented_by` attribute anywhere in
`RequestProject`.  (Note that `--glob '!Scratch/**'` does not in fact exclude
`RequestProject/Scratch`, since the glob is matched against the whole path; the
scan above therefore covers `RequestProject/Scratch` as well, and it is clean
too.)

```text
$ rg -n '^import RequestProject\.Scratch' \
    RequestProject --glob '*.lean' --glob '!Scratch/**'
RequestProject/Scratch/AE3ReductiveOverlapRecoveryOverclaim.lean:1:import RequestProject.Scratch.SGA3RootBigCellOverclaim
RequestProject/Scratch/MoonenAE3ReducedOverlapCoreOverclaim.lean:2:import RequestProject.Scratch.AE3ReductiveOverlapRecoveryOverclaim
```

Both matches are `Scratch` importing `Scratch` (again a consequence of the glob
not excluding that directory).  Re-run with a path-correct exclusion:

```text
$ rg -n --glob '*.lean' --glob '!RequestProject/Scratch/**' \
    '^import RequestProject\.Scratch' RequestProject
(no matches)
```

So no non-scratch module imports the scratch namespace.

---

## 8. Acceptance criteria

| criterion | state |
| --- | --- |
| the repository is clean | yes — working tree committed, no stray edits |
| the full build succeeds | yes — `Build completed successfully (8301 jobs)` |
| the gate framework compiles | yes — `GateTests` and `GateReport` build; 21 regression expectations met |
| the trivial model compiles | yes — `TrivialMoonenModel`, `TrivialAE3Model`, `Claim592Erasure` build |
| the toy model compiles with positive and negative witnesses | yes — see §4; no `sorry` |
| no proxy semantic definition is advertised as Vasiu's actual semantics | yes — renamed `Toy…`, quarantined, warned, unused by any blueprint module |
| no half-finished global Hodge-cover inversion remains | yes — see §6 |

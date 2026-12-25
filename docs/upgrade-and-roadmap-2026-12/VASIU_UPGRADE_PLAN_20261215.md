# VasiuFormalization upgrade plan: Lean v4.37.0-rc1, Mathlib 6b934b0, AxiomMath/Stacks

Date: 2026-12-15. This is a plan only: nothing in the repo or on GitHub has been changed.
Based on: `VASIU_UPGRADE_ESTIMATE_20261215.md` (measurements) and `VASIU_FULL_PROGRAM_ESTIMATE_20261215.md`.
Total: **2 to 4 weeks**, in 7 phases with a gate at the end of each.

## Decisions needed from you before Phase 1

1. **One-off build exception.** AGENTS.md forbids repository-wide builds. The bump needs one full build of
   `RequestProject` per Mathlib hop (4 in total, including the baseline). Proposed wording for AGENTS.md:
   "Exception for the Lean/Mathlib upgrade on branch `upgrade/v4.37-stacks` only: a full
   `lake build RequestProject` may run once at each hop gate. No semantic gates or audit reports."
2. **Where builds run.** This cloud machine cannot reach `cache.mathlib.org`, so it would have to compile Mathlib
   from source at every hop (most of a day each). Recommended: your Mac, in a Claude Code session there.
   Alternative: allow `cache.mathlib.org` for this environment.
3. **`verification/` and `Verification/` snapshots** (2,926 `.lean` files, 187 MB, outside the build target).
   Recommended: move them to a separate archive branch before the bump, so they don't confuse searches and
   renames. Keeping them costs nothing at build time.
4. **At the end:** whether to fast-forward `main` to the upgraded branch (Phase 7).

## Phase 0: baseline (half a day)

- Branch `upgrade/v4.37-stacks` from `claude/amazing-pasteur-3gi1or` (HEAD 2026-11-28).
- On the current pin: `lake exe cache get && lake build RequestProject 2>&1 | tee logs/baseline.log`.
- Record: errors (expect 0), warning count, build time, and `#print axioms` for the public endpoints in
  `RequestProject/Vasiu/TargetMSourceFaithful.lean` (save as `logs/baseline_axioms.txt`).
- **Gate:** baseline builds clean. If it does not, fix that first and keep it out of the upgrade's diffs.

## Phases 1–3: three Mathlib hops

Three hops instead of one jump, because Mathlib deletes renamed names after about six months: going straight to
December turns many Feb–April renames into bare "unknown identifier" errors. At each intermediate hop they
still show as deprecation warnings that name the replacement.

| Phase | Mathlib rev | Lean toolchain | Time |
|---|---|---|---|
| 1 | tag `v4.31.0` (about May 2026) | copy Mathlib's `lean-toolchain` at that tag | 4–7 days |
| 2 | tag `v4.34.0` (about Aug 2026) | same rule | 3–6 days |
| 3 | `6b934b0b2183659763bd0716608b0d4dd9a81cb4` (2026-12-02, Stacks' pin) | `leanprover/lean4:v4.37.0-rc1` | 3–6 days |

Each hop, same recipe:
1. Edit `rev` in `lakefile.toml` and copy `lean-toolchain` from Mathlib at that rev.
2. `lake update mathlib && lake exe cache get`.
3. Fix the six moved imports first, wherever they break (15 files, which block 3,796 downstream files):
   `Algebra.Exact` → `Algebra.Exact.Basic`; `CategoryTheory.Monoidal.Cartesian.Grp_` → `…Grp`;
   `CategoryTheory.Monoidal.Mon_` → `…Mon`; `Data.Real.Sqrt`; `AlgebraicGeometry.RationalMap`;
   `Tactic.LinearCombination'`. Look up each new path in Mathlib at that rev.
4. At the hop where Mathlib's root `IsRegularLocalRing` first appears: delete the root-namespace class in
   `External/FLT/SmoothRegular/Base.lean` and use Mathlib's (41 downstream files). Keep the
   `VasiuICM.Foundations` copy and add one equivalence lemma.
5. Build in import order, bottom layer first: `External` → `Foundations` → `Verified` → `Crystalline` →
   `Reuse` → `Conditional` → `Concrete` → `Vasiu`. Use `lake build RequestProject.<Folder>` targets, so errors
   show up layer by layer (the import chain is 144 deep).
6. Rename deprecated names using the replacement in each warning (about 1,030 uses in about 450 files;
   `TensorProduct.induction_on` alone is 388). Do this mechanically with one script per hop, not file by file.
7. Fix real breakage (changed statements, implicit arguments, simp sets, tactic behaviour). Rules: no `sorry`,
   no new `axiom`, no raised heartbeats except one-line local `set_option` with a comment, no weakened
   theorem statements. A proof that can't be repaired quickly goes on a list, not into a workaround.
8. **Gate:** full `lake build RequestProject`, 0 errors; `#print axioms` on the endpoints matches the baseline;
   commit and tag `hop-v4.31`, `hop-v4.34` or `hop-6b934b0`. Each tag is a rollback point.

## Phase 4: add Stacks (half a day)

```toml
[[require]]
name = "Stacks"
git = "https://github.com/AxiomMath/Stacks"
rev = "0fda22615cc667db43a1f335ab21abba659c976e"  # main, 2026-12-05
```

- `lake update Stacks`, then check that `lake-manifest.json` has exactly one Mathlib rev, `6b934b0`.
- Add `RequestProject/Bridge/Stacks.lean` as the **only** file that imports Stacks, with single-file imports.
  Never `import Stacks` or a whole folder: there is no Stacks cache, and a folder like Crystalline is about
  7,000 files (10–20 hours to compile).
- Start with the fpqc-affine-descent file (Stacks 02L5, about 62 files to compile) and time it.
- **Gate:** the bridge file builds, and the Stacks closure compile time is recorded.

## Phase 5: targeted switch to Stacks and Mathlib (3–7 days)

Pattern for each item: state an equivalence between the local notion and the Stacks or Mathlib one in
`RequestProject/Bridge/`, prove the local theorem from the imported one, then let consumers switch gradually.
Bridge, don't rewrite.

| Order | Item | Source | Time |
|---|---|---|---|
| 1 | Effective fpqc descent of affineness (the repo's named "single general obstruction") | Stacks 02L5, `isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact` | 1–2 days |
| 2 | Relative Spec | Stacks relative-Spec constructions | 1–2 days |
| 3 | fpqc locality of flatness and finite presentation (02VM algebraic layer) | Stacks `…isLocalAtTarget_fpqc` family | 1 day |
| 4 | Smooth ⇒ regular stalks, Jacobian criterion | Stacks `atPrime_isRegularLocalRing_of_smoothAt` and neighbours | 1–2 days |
| 5 | Smooth over a field ⇒ reduced | Stacks `isReduced_of_smooth_over_field` | under 1 day |
| 6 | Normal ⇒ coproduct of integral schemes | Stacks `isNormal_iff_exists_iso_coproduct` | 1 day |
| 7 | Geometrically connected fibres hypothesis | Mathlib `GeometricallyConnected` | half a day |
| 8 (for M1, optional now) | Curve Serre duality and genus over a field; genus-one Weierstrass models | Stacks `CurveDuality.serreDualityLinearEquiv`, `Curves/GenusOne/` | 2–3 days |

Each item: check the Stacks statement against what the consumer needs before writing the bridge (the
estimate matched by name and tag only). If the hypotheses differ, record it in `MATHLIB_GAPS.md` and skip it.
**Gate:** full build, 0 errors; `MATHLIB_GAPS.md` updated for each "still absent" item that is now closed.

## Phase 6: verification (1 day)

- Full build once more from a clean `.lake/build` for `RequestProject`.
- `#print axioms` on all public endpoints: only `propext`, `Classical.choice`, `Quot.sound`.
- `grep` for `sorry`, `admit`, `axiom`, `native_decide` in code (not comments): expect 0, as now.
- Diff of theorem statements against the baseline for `RequestProject/Vasiu/TargetMSourceFaithful.lean` and the
  roadmap's checked endpoints: statements must not have weakened.

## Phase 7: tidy up (half a day, needs your yes for the GitHub steps)

- Update `lean-toolchain` notes in README, PROJECT_STATUS and AGENTS.md (remove the build exception).
- Retire `claude/vigilant-feynman-rglq6l` (fully contained). Fast-forward `main` if you choose to.
- Write `docs/STACKS_DEPENDENCY.md`: pinned rev, allowed import files, and the rule that a Stacks update means
  a Mathlib bump in lockstep.

## Time summary

| Phase | Time |
|---|---|
| 0 Baseline | 0.5 day |
| 1–3 Mathlib hops | 10–19 days |
| 4 Add Stacks | 0.5 day |
| 5 Targeted switch | 3–7 days (+2–3 for the optional M1 item) |
| 6–7 Verification and tidy-up | 1.5 days |
| **Total** | **about 2 to 4 weeks** |

## Risks to watch

- The hops are the unknown: changed lemma statements and tactic behaviour across 9 Lean releases were not
  measurable without a build. If Phase 1 takes over 7 days, re-estimate Phases 2–3 from its actual error count.
- Stacks moves fast and its Frontier part is unreviewed. Pin the rev; don't follow `main`.
- Mac build time: a full `RequestProject` build was never timed. Phase 0 gives the real number.

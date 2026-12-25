# VasiuFormalization → Lean v4.37.0-rc1 + Stacks: effort estimate

Date: 2026-12-15. Assessment only: nothing was changed, committed or pushed on GitHub. All measurements were made on local read-only clones.

## Short answer

- Only one branch needs upgrading: **`claude/amazing-pasteur-3gi1or`** (7,796 files, 763k lines in `RequestProject/`). Every other branch is an older snapshot of it or a docs-only side branch.
- **(a) Version bump** (Lean v4.28.0 → v4.37.0-rc1, Mathlib 2026-02-16 → 2026-12-02, about 9.5 months): estimate **1.5 to 3 weeks of calendar time**, with most of the cost in rebuild time rather than in typing. Confidence is low because no build could run here (see "What blocked the trial build").
- **(b) Switching foundations to Stacks/Mathlib**: **3 to 7 days** for the targeted switch (import the half-dozen results the repo lists as "still absent", replace the one definition that now collides with Mathlib, add bridge lemmas). A full replacement of every home-built foundation would add 1 to 2 more weeks and buys little.
- `require Stacks` brings in only Mathlib (not Weil, Mordell or MMP), and Lake compiles only the Stacks files that are actually imported. Narrow imports pull 22 to 230 Stacks files. Importing whole Stacks folders pulls 7,000 to 15,000 files, and there is no prebuilt cache for Stacks, so imports must be chosen narrowly.

## 1. Branches

| Branch | Last commit | Lean | Mathlib | Lean files in `RequestProject/` | Lines | Real `sorry` / `admit` / `axiom` |
|---|---|---|---|---|---|---|
| `main` | 2026-09-22 | v4.28.0 | tag v4.28.0 = `8f9d9cf` (2026-02-16) | 1,087 | 290,814 | 0 / 0 / 0 |
| `archon-pilot` | 2026-09-22 | same | same | identical to `main` (same commit `ba10fd1`) | | |
| `codex/bgv356-audit-memo` | 2026-11-12 | same | same | `main` + 2 commits, only two markdown memos (BGV356, Tan route) | | |
| `claude/vigilant-feynman-rglq6l` | 2026-11-10 | same | same | 7,539 | about 730k | 0 / 0 / 0 |
| `claude/amazing-pasteur-3gi1or` | 2026-11-28 | same | same | 7,796 | 763,483 | 0 / 0 / 0 |

- History: `vigilant-feynman` = `main` + 1,074 commits; `amazing-pasteur` = `vigilant-feynman` + 42 commits (558 files, +123.5k lines). So the branches form one line, and `amazing-pasteur` contains all of them. It is the most active and the newest, so it is the one to upgrade.
- Other dependencies (all branches share one `lake-manifest.json`): only Mathlib and its usual companions (batteries, aesop, Qq, plausible, proofwidgets v0.0.87, importGraph, LeanSearchClient, Cli). `third_party/fermats-last-theorem` is vendored source, not a Lake dependency.
- `sorry`/`admit`/`axiom`: grep finds 69 / 5 / 2 text hits on `amazing-pasteur`, but all of them are in comments or docstrings. Real counts in code are 0.
- `amazing-pasteur` also carries 2,926 `.lean` files under `verification/` and `Verification/` (187 MB of probe snapshots). They are outside the Lake target (`globs = ["RequestProject.+"]`), so they need no upgrade. Deleting or archiving them before the bump would make the repository lighter.
- Structure of `RequestProject/` on `amazing-pasteur`: `Vasiu` 5,023 files / 403k lines; `Reuse` 1,631 / 117k; `Conditional` 274 / 83k; `External` (FLT port) 307 / 47k; `Crystalline` 152 / 37k; `Verified` 152 / 28k; `Concrete` 84 / 22k; `Foundations` 51 / 8k. The longest import chain is 144 files deep, which matters because errors have to be fixed roughly in import order.

## 2. Trial bump: what I could and could not measure

### What blocked the trial build
I created a scratch copy of `amazing-pasteur`, set `lean-toolchain` to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `6b934b0`, and installed the toolchain. `lake exe cache get` then failed for all 9,161 files because this cloud machine is not allowed to reach `cache.mathlib.org` (HTTP 403 from the network proxy). Compiling Mathlib from source on this 4-core machine would take most of a day, so I stopped there and **no error counts from a real build exist**. The scratch copy has been deleted.

To get real numbers, either the network rule for `cache.mathlib.org` needs to allow it here, or the trial can run on your Mac (where `lake exe cache get` normally works).

### What I measured instead, by comparing old and new Mathlib source
I diffed Mathlib `8f9d9cf` (Feb 16) against `6b934b0` (Dec 2): 7,648 → 8,739 files, 273 files removed, 1,364 added.

| Kind of change | Count in `amazing-pasteur` | Certainty | Effort |
|---|---|---|---|
| Imports of Mathlib files that no longer exist (`Algebra.Exact` → `Algebra.Exact.Basic`, `Monoidal.Cartesian.Grp_` → `Grp`, `Monoidal.Mon_` → `Mon`, `Data.Real.Sqrt`, `AlgebraicGeometry.RationalMap`, `Tactic.LinearCombination'`) | 6 modules, 15 files | certain | an hour or two, but these 15 files sit under **3,796** other files, so nothing downstream can even be checked until they are fixed |
| Imports of files Mathlib now marks deprecated | 11 modules, 29 files | certain | warnings only |
| Name collision: `External/FLT/SmoothRegular/Base.lean` declares `class IsRegularLocalRing` in the root namespace, and new Mathlib now has its own root `IsRegularLocalRing` (`Mathlib/RingTheory/RegularLocalRing/Defs.lean`, tagged Stacks 00KU, same definition as FLT's) | 1 file, 41 downstream | certain | half a day: delete the local class and use Mathlib's |
| Uses of names Mathlib deprecated after Feb 16 (e.g. `TensorProduct.induction_on` 388 uses, `LinearEquiv.coe_coe` 84, `Set.mem_setOf_eq` 80, `AlgHomClass.toAlgHom` 29) | about 125 names, about 1,030 uses, about 450 files | fairly reliable (matched on qualified names) | warnings now; mostly find-and-replace |
| Uses of old deprecated aliases that Mathlib deleted since Feb | about 830 uses, about 170 files | rough (suffix matching, some false hits) | errors, no hint from Lean |
| Changed statements, implicit arguments, simp lemma sets, instance paths, Lean tactic behaviour (9 Lean releases, v4.28 → v4.37), heartbeat timeouts | unknown | only a build can show this | usually the bulk of a bump this long |

Note on deprecation windows: the oldest deprecations still present in the new Mathlib date from May 2026. Names renamed between Feb and April 2026 have already been deleted, so they fail with "unknown identifier" and no hint. That is the main argument for stepping stones.

### Stepping stones
The jump is too large to do in one step comfortably. Mathlib has release tags for each Lean version (v4.29.0 … v4.37.0). Recommended path, three hops:
1. Mathlib `v4.31.0` (about May 2026): renames from Feb to April still show as deprecation warnings with the new name.
2. Mathlib `v4.34.0` (about August 2026).
3. Mathlib `6b934b0` on Lean v4.37.0-rc1 (Stacks' exact pin; required, because a downstream project must use the same Mathlib commit as Stacks).

Each hop needs a full rebuild of `RequestProject` (7,796 files). The repo's AGENTS.md forbids repository-wide builds during normal work, so the bump would need an explicit one-off exception from you.

## 3. Depending on Stacks

- `AxiomMath/Stacks` (main, 2026-12-05): Lean v4.37.0-rc1, Mathlib `6b934b0`, Apache 2.0. Its `lakefile.toml` requires **only Mathlib**. Weil, Mordell and MMP are not pulled in.
- 64,213 files (441 in StacksCore, 63,772 in StacksFrontier), about 18.4M lines. Uses Lean's module system (`module` / `public import`); ordinary files can import it.
- Lake compiles only the import closure of what you import. Measured closures (Stacks files, not counting Mathlib, which comes from the cache):

| Import | Stacks files pulled | Lines |
|---|---|---|
| `…Descent.Modules.FaithfullyFlatEffective` (fpqc descent of modules, tag 023N) | 22 | 7.4k |
| `…Descent.FpqcAffine` (affine morphisms descend along fpqc covers, tag 02L5) | 62 | 19.6k |
| `…Properties.NormalCoproduct` (normal scheme = coproduct of normal integral schemes) | 111 | 51k |
| `…RingTheory.AdicCompletion.PermanenceOfProperties` (regularity and completion) | 230 | 100k |
| all of StacksCore | 441 | 37k |
| all of `AlgebraicGeometry/Crystalline/` | 6,933 | 2.3M |
| all of `AlgebraicGeometry/GroupScheme/` | 15,101 | 4.7M |

- Build time: not measured here (no Mathlib cache). My estimate, assuming 20 to 40 seconds per file on 4 cores: narrow imports 5 to 40 minutes once; a whole folder like Crystalline 10 to 20 hours; a faster Mac roughly a third of that. Stacks says a cache for its compiled files is planned; until then, import single files, never folders or `Stacks`.
- Lake still clones the whole Stacks repository (about 1.4 GB checkout) on `lake update`.

## 4. Overlap: what VasiuFormalization built itself vs what now exists

Source of the list: the repo's own `MATHLIB_GAPS.md` and the `Foundations/`, `Verified/`, `Crystalline/` folders. "Stacks" means a declaration exists in StacksCore/StacksFrontier (found by name search, not by checking each statement).

| Built or needed in VasiuFormalization | New Mathlib (Dec 2) | Stacks | Switching cost |
|---|---|---|---|
| Regular local rings (two local copies: `Foundations/RegularLocalRing.lean` in `VasiuICM.Foundations`, and FLT's root-level class) | yes, `IsRegularLocalRing` | uses Mathlib's | forced for the FLT copy (collision). The `VasiuICM` copy can stay, or be bridged with an equivalence lemma, 0.5 to 1 day |
| Smooth ⇒ regular stalks; Jacobian criterion (`Foundations/JacobianIndependence`, `StandardSmoothRegular`, `Conditional/Va3SmoothStalksRegular`) | no | yes (`atPrime_isRegularLocalRing_of_smoothAt`, `closedFibre_atPrime_isRegularLocalRing_of_smooth`, Jacobian-criterion files) | 1 to 2 days to bridge; could retire about 1.5k local lines |
| Smooth over a field ⇒ reduced (`Verified/SmoothOverFieldReduced`) | no | yes (`isReduced_of_smooth_over_field` and variants) | under 1 day |
| Locally noetherian with domain stalks ⇒ coproduct of integral schemes (`Foundations/NormalSchemeComponents`) | no | yes (`isNormal_iff_exists_iso_coproduct`) | 1 day; hypotheses differ (normal vs domain stalks) |
| Geometrically connected fibres (`Crystalline/AbelianSchemeCore`, as an isolated hypothesis) | yes, `GeometricallyConnected` class | yes | 0.5 day to restate the hypothesis |
| **Still absent per MATHLIB_GAPS**: effective fpqc descent for affine morphisms / descent of affineness | no | yes (`isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact`, 02L5) | this is the repo's named "single general obstruction"; 1 to 2 days to connect |
| **Still absent**: relative Spec | no | yes (several relative-Spec constructions) | 1 to 2 days; definitional mismatch likely |
| **Still absent**: fpqc locality of flatness / finite presentation (02VM algebraic layer) | no | yes (`…isLocalAtTarget_fpqc` family) | 1 day |
| Effective faithfully flat descent of modules and algebras (`Verified`, round 6Q) | no | yes (`isEffectiveDescentMorphismForModules_of_faithfullyFlat`, 023N) | optional, 1 day |
| Henselian / strictly henselian inputs (`Conditional/StandardHenselianLocalAlgebra`) | partial | partial | not checked in detail |
| Tame invariants of étale algebras, Reynolds retraction (`Verified/TameInvariant*`) | no | partial (fixed points of Galois actions on étale stalks) | keep local versions |
| Group schemes as group objects over a base (`GrpObj`, 261 uses) | yes, same encoding | builds on Mathlib's | no change needed |
| Universal vector extension, vector groups, Ga-torsor descent (`Crystalline/`, Messing) | no | no (only Galois-torsor results) | keep local |
| p-divisible groups, Dieudonné theory | no | no | keep local |
| Divided powers, crystalline site | divided powers yes | crystalline site and PD envelopes yes (about 1,000 files) | only if Vasiu's crystalline part moves to the crystalline site; large closure (above) |
| Witt vectors | yes | uses Mathlib's | none |
| Néron models | no | only Néron smoothing / blow-up algebra | keep local |

Universe and structure choices: Stacks uses Mathlib's `Scheme.{u}` and `Over` categories like VasiuFormalization, so no universe mismatch is expected. The real cost is that local lemmas are stated for local predicates, so each switch needs an equivalence lemma between the local notion and the Stacks/Mathlib one, then a gradual swap. I suggest bridging rather than rewriting.

## 5. Estimate

Times are agent working time plus build waits, for one person directing AI agents. They assume the Mac (with the Mathlib cache) does the builds.

| Branch | (a) Version bump | (b) Switch to Stacks/Mathlib | Notes |
|---|---|---|---|
| `claude/amazing-pasteur-3gi1or` | 1.5 to 3 weeks: about 1 day for imports and the collision, 2 to 4 days for renamed and deprecated names, the rest for real API and tactic breakage, which is unmeasured; 3 full rebuilds | 3 to 7 days targeted (the still-absent blockers + forced swaps); +1 to 2 weeks for full replacement, not recommended | the only branch worth upgrading |
| `claude/vigilant-feynman-rglq6l` | 0 extra: contained in `amazing-pasteur` | 0 | retire after the upgrade |
| `main`, `archon-pilot` | about 2 to 4 days if upgraded on its own (1,087 files), but it is a September snapshot of the same work | same items | upgrading separately would duplicate work; better to fast-forward `main` to the upgraded branch |
| `codex/bgv356-audit-memo` | 0 (docs only) | 0 | merge or keep as notes |

### Risks
- **The main unknown is the build.** The table in section 2 covers only changes visible from source. Changed lemma statements and tactic behaviour across 9 Lean releases usually make up most of a bump this long, so the real figure could land at the top of the range or beyond it.
- **Cascade.** With a 144-deep import chain, fixes are serial: each layer must compile before the next shows its errors.
- **Build policy.** AGENTS.md bans repository-wide builds; the bump needs at least 3 full builds and an explicit exception.
- **Stacks is moving.** StacksFrontier is AI-written and unreviewed; names may change when files move to StacksCore. Pin a Stacks commit, and expect each future Stacks update to force a Mathlib bump in lockstep.
- **No Stacks cache.** Careless imports can add hours of compile time per clean build.
- **Not verified here:** that each Stacks result listed above matches the exact statement VasiuFormalization needs (I matched by name and tag, not by reading every statement), and whether `amazing-pasteur` currently builds cleanly on its own pin (no baseline build was possible).

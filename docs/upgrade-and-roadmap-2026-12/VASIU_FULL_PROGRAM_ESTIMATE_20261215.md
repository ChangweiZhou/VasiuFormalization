# What it would take to finish the whole Vasiu formalization

Date: 2026-12-15. Estimate only: nothing was built, changed or pushed.
Branch read: `claude/amazing-pasteur-3gi1or` (HEAD 2026-11-28, Lean v4.28.0, 7,796 modules, ~763k lines).
Compared against: AxiomMath/Stacks `main` 0fda22615 (2026-12-05, Lean v4.37.0-rc1) and Mathlib 6b934b0.
Companion: `VASIU_UPGRADE_ESTIMATE_20261215.md` (the toolchain upgrade itself).

## 1. Short answer

| Goal | What "done" means (the repo's own gates) | Estimate with Stacks | Without Stacks |
|---|---|---|---|
| 0. Upgrade + glue Stacks | Lean v4.37.0-rc1, Mathlib 6b934b0, own duplicates replaced by Stacks | 2–4 weeks | — |
| 1. **M1** | A nondegenerate modular (GL2, level 3) A1 invocation with its source geometry constructed | **6–12 person-months** | 8–15 person-months |
| 2. M2-DH | A separate actual D_n^H application, n ≥ 4 (via GST §8.2.4) | +6–12 person-months after M1 | similar |
| 3. **Target M** = Va3 Theorem 2, source-faithful, all chapters | Integral canonical models of Shimura varieties of preabelian type | **4–7 person-years** (team of 3–4 over ~1.5–2.5 years) | 5–9 person-years (the repo's own 2026-09-20 figure) |

Confidence: medium for step 0, low-to-medium for M1, low for Target M. Research-level formalization rarely
lands inside its first estimate.

## 2. Where the program stands (from its own documents)

- Completion gates in `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md` §6: specification correction (done),
  source-faithful conditional transfer, M1, M2-DH. "Target M remains open."
- `PROJECT_STATUS.md` (2026-11-20): the modular GL2 prime-to-p tower is an actual `FullPrimeToPICM` feeding
  `TargetMSourceFaithfulInput`. Remaining inputs: `ModularLevelwiseExtension` and the generic identification with
  the actual Shimura variety plus Hecke equivariance. M1 and Target M are open.
- Roadmap §4–5, still open for M1: global invariant-differential descent; the Néron model and its mapping
  property for the universal curve; good reduction from the full prime-to-p marking; levelwise extension for the
  genuine healthy-regular class (needs purity); identification of the compatible finite schemes with the modular
  moduli schemes, Hecke compatibility, reciprocity, uniqueness.
- October–November work (≈1,100 commits since 2026-09-22) went mostly into elliptic-curve foundations for the
  modular route: identity-stalk DVR, residues, positive-divisor H0, local Weierstrass models. Its own notes list
  as still open: H1 rank, arbitrary-field curve Serre duality, relative Riemann–Roch, cohomology and base change.
- Vasiu-specific apparatus still missing on the newest branch (same as in September): EEP (0 files),
  strongly smooth (0), special quadruples (0), any proof of Va3 6.1.2* (0). "Healthy" now appears in 148 files and
  Néron in ~1,000, but as interfaces and ported FLT material, not finished theorems.
- The repo's `RequestProject/Crystalline/` folder is mostly abelian schemes, Drinfeld level structure and the
  universal vector extension. It has no crystalline site or crystalline cohomology; Dieudonné crystals are a
  boundary file.

## 3. What Stacks and new Mathlib would close

Measured by searching the Stacks source, not its README.

| Open need in the program | In Stacks / new Mathlib? | Effect |
|---|---|---|
| Serre duality, genus and H1 of a proper curve over a field | **Yes**: `CurveDuality.serreDualityLinearEquiv`, Stacks 0BS2/0BY8 | Closes the repo's "arbitrary-field curve Serre trace and perfect pairing" item and the field-level H1 rank. Relative (family) versions are still open. |
| Genus-one curves, Weierstrass model existence | **Yes**: `Curves/GenusOne/` (23 files incl. `WeierstrassCurveExists`, `WeierstrassModel`) | Overlaps the repo's October local-Weierstrass work over fields. |
| Riemann–Roch on curves | Partly (59 files, over fields) | Relative Riemann–Roch still open. |
| fpqc descent for affine morphisms, relative Spec, module descent | Yes (Stacks 023N, 02L5 and neighbours) | Already counted in the upgrade estimate. |
| Smooth ⇒ regular stalks, `IsRegularLocalRing`, Jacobian criterion | Yes | Same. |
| Purity classes, flat-impurity results | Partly (`IsPurityClass`, `ImpurityDiagram`) | Raynaud–Gruson style purity. Not Vasiu's purity for abelian schemes over healthy schemes. |
| Crystalline site, crystals, divided-power envelopes, crystalline–de Rham comparison (07MW, 07MZ), F-crystals | **Yes**: ~1,000 files, ~379k lines in `StacksFrontier/AlgebraicGeometry/Crystalline` | The biggest saving. The September estimate priced Chapter 5 assuming no crystalline cohomology anywhere. |
| Dieudonné theory, p-divisible groups, crystalline Dieudonné functor for abelian schemes | **No** (only EGA "Dieudonné" citations) | Still to build, or port from the FLT donor (862 Dieudonné files on Lean 4.33.1). |
| Néron models, Néron–Ogg–Šafarevič, good reduction | **No** | Port from FLT donor + own work. |
| Abelian schemes beyond the basic class `IsAbelianScheme` | Thin (25 files) | Repo's own and FLT's stay. |
| Shimura data and varieties, Hodge cycles, Hecke actions | **No** | Own work. |
| EEP, healthy schemes, strongly smooth, integral canonical models | **No** | Own work; this is the paper itself. |

Side benefit of the upgrade: the FLT donor the repo already borrows from is on Lean 4.33.1. Once the repo is on
4.37, porting Néron and Dieudonné material from it gets easier than today's back-porting to 4.28.

## 4. How the estimate was built

- Starting point: the repo's own `VASIU_SOURCE_COVERAGE_AND_WORK_ESTIMATE_2026-09-20.md`: ~53 Va3 results need new
  proof at 2–6 weeks each; Ch. 3–4 1–1.5 person-years, Ch. 6 1.5–2.5, Ch. 5 1.5–3, plus 3–6 months of definitions
  (EEP, p-healthy, strongly smooth, codimension-2 extension of abelian schemes). Total 5–9 person-years.
- Adjustments:
  - Ch. 5: Stacks supplies the crystalline cohomology foundations. Dieudonné theory, Hodge cycles and
    Fontaine–Laffaille-type steps are still missing. 1.5–3 → about 1–2 person-years.
  - Ch. 3–4: curve duality, descent and regularity from Stacks save roughly 1–3 months.
  - Upgrade cost added (2–4 weeks). Progress since September on the Vasiu layer itself is small; most new work
    is modular-route foundations, which counts toward M1, not toward the general theorem.
- Result: 4–7 person-years for Target M.
- M1 is priced separately from the roadmap's open M1 list. The two long poles are Néron model + good reduction
  (no Stacks help; FLT donor helps) and the Shimura identification + Hecke equivariance. With Stacks: 6–12
  person-months.

## 5. What could change these numbers

- Agent throughput. The repo added ~470k lines in ten weeks, but its own roadmap warns not to read line or commit
  counts as progress, and M1 stayed open throughout. Person-months here mean expert-steered effort, whether done
  by people or agents.
- Stacks is a frontier project (`StacksFrontier` is 99% of it) that changes fast. Each time the repo re-pins
  Stacks, expect a week or so of repair.
- Chapter 5 is still the least reliable band. If the intended route (modular A1 via GST §8.2.4) avoids most of
  Chapter 5, Target M drops toward the low end.
- Not checked: whether Stacks' crystalline–de Rham comparison has the generality Vasiu needs (smooth over a
  p-adic base, with Frobenius), and whether its curve results hold over a general base rather than a field.
  No Lean build was run, so no statement here has been compiled against the repo.

## 6. Suggested order

1. Upgrade and switch to Stacks for the overlapping foundations (2–4 weeks).
2. Finish M1 on the modular route, porting Néron and good-reduction material from the FLT donor.
3. Re-estimate Target M after M1, with Chapter 5's real route known.

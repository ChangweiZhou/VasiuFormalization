> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Coverage — iteration 16 update (henselian interface, factor selection, completed base change)

VERIFIED this iteration:
- `existsUnique_proj_of_map_to_local`, `existsUnique_factor_of_map_to_local` —
  a map to a local ring selects a unique factor (new-prompt §3).
- `factorProjection`, `factorIdempotent` + idempotent/orthogonality/sum-to-one
  and projection-of-own-idempotent lemmas (new-prompt §3).
- `completedBaseChange_moduleFinite`, `completedBaseChangeSection` (+ tmul simp
  rules) — abstract completed base change `Ĉ = R ⊗_{R₀} C` (new-prompt §7).

INTERFACES corrected / added:
- `HenselianFiniteAlgebraDecomposition` now requires `[HenselianLocalRing R]`,
  `Fintype`/`DecidableEq` index (new-prompt §2, issue 1).
- `HenselianFactorFunctoriality` (new-prompt §4) + `factorIndexAction`.
- `GSTCompletedLocalBaseData` — completed strictly henselian local base
  (new-prompt §5, issue 2).

OPEN (unchanged; require the geometric completion instance, per §28 not
packageable): completed quotient action & invariants (§8–§9), factor
transitivity vs. `decompositionSubgroup` (§12–§13), split/full order-two
dichotomy (§14), first-bad-stage (§18), horizontal parity (§21),
`sectioned_finite_twoGroup_localCover_isEtale` (§24), `WittLiftToCoverData`
(§25), finite-level GST (§27).

---

# Coverage — iteration 15 update (finite henselian base-change correction)

Architectural correction applied: the finite adjacent object over `R_i` is the
base-changed algebra `C_{i+1} = (q_i.primeCompl)^{-1} A_{i+1}`, not the upper-prime
localization `Localization.AtPrime q_{i+1}`.

VERIFIED this iteration:
- `isInvariant_localization` — `(M^-1 B)^Q = M^-1 A` (generic localized fixed ring).
- `adjacent_selectedLocal_isInvariant` — `C_{i+1}^{Q_i} = R_i`.
- `adjacentBaseChange_moduleFinite` — `Module.Finite R_i C_{i+1}`.
- `adjacentBaseChangeSection` — the section extends to `C_{i+1} -> V`.
- `SwapInvariants.*` — diagonal-invariants argument for the split order-two factor.

CONDITIONAL (standard external packages, `Conditional/StandardHenselianLocalAlgebra.lean`):
`HenselianFiniteAlgebraDecomposition`, `StrictHenselianEtaleLocalTrivialityPackage`,
`HeightOneLocalizationDVRPackage` — standard local algebra, references in-file.

OPEN (downstream of the henselian decomposition; Vasiu-specific, to be proved):
factor selection, factor-index transitivity vs. `decompositionSubgroup`, the
split/full order-two dichotomy, first-bad-stage selection, horizontal parity,
`sectioned_finite_twoGroup_localCover_isEtale`, Witt-lift interface, finite-level
GST conclusion.  See `GST_LOCAL_BASE_AUDIT.md`.

---

# Coverage — iteration 10 update

Deliverables of the current iteration protocol (sectioned quadratic stage):
1. Invariant-ring data corrected with injective algebra map. DONE
   (`FiniteGroupQuotientData.algebraMap_injective`).
2. Inadequate `SectionedQuadraticNormalizationData` / `...Etale` removed/demoted
   to `Open`. DONE.
3. `QuadraticGenericFiberData` (actual `Frac(E)=Frac(R)(√z)`). DONE.
4. `fractionRing_squareRepresentative`. DONE (Verified).
5. `fractionField_quadratic_squareclass_normalForm`. DONE (Verified).
6. Adjusted root `exists_adjustedRoot`. DONE (Verified).
7. `adjustedRoot_mem_normalization`. DONE (Verified).
8. DVR element derived from the section. DONE (inside
   `section_rules_out_vertical_squareclass`).
9. `section_rules_out_vertical_squareclass`. DONE (Verified) — protocol §18
   acceptance criterion.
10. `sectioned_quadratic_squareclass_is_unramified`. DONE (Verified) — main target.
11. `sectioned_quadratic_normalization_isEtale`. OPEN (conjecture in
    `Open/SectionedQuadraticTargets.lean`; integral-closure uniqueness not
    formalized).
12. `TwoGroupInvariantTowerData` precise open interface. DONE (Open).
13–17. Downstream call sites documented; docs + `#print axioms` updated; clean
    `lake build`; no `sorry`/`admit`/custom axioms.

Status of GST finite-level work (protocol §15): Galois transitivity COMPLETE;
ordinary/canonical-lift density, sectioned-cover construction, the 2-group
invariant-ring tower, the first non-étale quadratic stage, Zariski–Nagata purity,
and the complete GST Cor. 8.2.3 conclusion remain conditional/open.

---

# Coverage — iteration 9 update

Deliverables of the current iteration protocol:
1. Affine elimination theorem renamed → `etale_of_purity_and_all_vertical_branches_etale`. DONE.
2. Finite-vs-étale terminology corrected (docstrings). DONE.
3. Stale `Open/GSTGaloisTower.lean` removed. DONE.
4. Ordinary-density interface corrected to density only
   (`WittLiftPointData`/`wittReductionSet`/`GSTCanonicalLiftReductionsDense`). DONE.
5. `FiniteGroupQuotientData` based on the actual invariant ring + `fixedRingEquiv`. DONE.
6. Prime transitivity derived (`primes_transitive_of_fixedRing`); `primes_transitive`
   field removed from `FiniteGaloisAlgebraData`. DONE (alternate acceptance target).
7. `SectionedQuadraticNormalizationData`. DONE.
8. Square-class normal-form theorem `quadratic_squareclass_normalForm`. DONE (PROVED).
9. `SectionedQuadraticNormalizationEtale` — stated as interface; Stage A + Stage B
   proved; full deduction + Stage C remain. PARTIAL (honest).
10. Finite 2-group index-two subnormal series. DONE (PROVED).
11. Ledger of the algebraic tower — `GST_8_2_QUADRATIC_STAGE_AUDIT.md`. DONE.
12. Exact call sites — `GST_8_2_QUADRATIC_STAGE_AUDIT.md`. DONE.
13. Docs updated. DONE.
14. Clean `lake build`. DONE.
15. No `sorry`/`admit`/custom axioms/unsafe. DONE.

Both acceptance targets: alternate PROVED in full; preferred with Stage A + Stage B
PROVED and the remaining deduction/Stage C stated as an interface.

---

# Coverage report and audit — Vasiu integral-model scaffold

# ============================================================
# Iteration 4 — generic lift → DVR extension → finite étale
# ============================================================

## I4.0 Build / versions

* Toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`).
* Mathlib: `v4.28.0` (`lakefile.toml`).
* `lake build` succeeds for all `RequestProject.*` modules; the tree has no
  `sorry`, `admit`, unsafe declarations, or custom axioms.

## I4.1 `#print axioms` for the principal new theorems (deliverable §15)

All of the following report exactly `[propext, Classical.choice, Quot.sound]`:

```
#print axioms VasiuICM.Verified.integral_algHom_to_fractionRing_factors
#print axioms VasiuICM.Verified.generic_kummer_root_forces_exponent_zero
#print axioms VasiuICM.Verified.kummerAlgebra_isEtale_of_exponent_zero
#print axioms VasiuICM.Verified.local_kummer_going_up
#print axioms VasiuICM.Verified.kummer_specialization_forces_exponent_zero
#print axioms VasiuICM.Kummer.kummerValueGroupIndex_eq
#print axioms VasiuICM.Kummer.no_vertical_ramification
```

## I4.2 Verified dependency graph (deliverable §11)

```
generic lift over Frac(R)
  → (Priority A) integral_algHom_to_fractionRing_factors  [integral closure]
  → (Priority B) generic_kummer_root_forces_exponent_zero → a = 0
       └── kummer_specialization_forces_exponent_zero  (DVR-valued core, §6.8.1)
  → (Priority D) kummerAlgebra_isEtale_of_exponent_zero  [finite étale]
  ⇒ local_kummer_going_up   (§10, over concrete rings)
       → Kummer.no_vertical_ramification
       → Conditional.tame_going_up_of_density_purity_and_descent  (global inputs assumed)
```

`RequestProject/Verified/` imports only Mathlib and other `Verified` files, so no
`Conditional`/`Open` proposition is used in the verified chain.

## I4.3 Deliverables map (§15)

| # | Deliverable | Where |
|---|---|---|
| 1 | compiling project, exact versions | `lean-toolchain`, `lakefile.toml` |
| 2 | no `sorry`/`admit`/unsafe/custom axioms | whole tree; see I4.1 |
| 3 | explicit statement of what was proved | `README.md`, this file |
| 4 | integral algebra map factors through DVR | `Verified.integral_algHom_to_fractionRing_factors` |
| 5 | generic fraction-field Kummer-root theorem | `Verified.generic_kummer_root_forces_exponent_zero` |
| 6 | component model with exponent on components | `Kummer.LocalKummerData` (`exponent`, `uAt` on `Comp`) |
| 7 | tame hypothesis `ℓ` a unit | `Kummer.LocalKummerData.hℓ_unit`, theorem arg `hℓunit` |
| 8 | finite étaleness of exponent-zero Kummer algebra | `Verified.kummerAlgebra_isEtale_of_exponent_zero` |
| 9 | restricted local going-up over concrete rings | `Verified.local_kummer_going_up` |
| 10 | renamed/conditional global `tame_going_up` | `Conditional.tame_going_up_of_density_purity_and_descent` |
| 11 | dependency graph | `README.md`, I4.2 |
| 12 | source ledger for monograph §§8.2.2–8.2.4 | `LEDGER.md` |
| 13 | updated README/CHANGELOG/COVERAGE/summary | these files |
| 14 | missing Mathlib infrastructure | I4.5 |
| 15 | `#print axioms` output | I4.1 |

## I4.4 Directory classification (§14)

* **Verified** (`RequestProject/Verified/`): DVR valuation theorem
  (`KummerValuation`), fraction-field integrality/factorization
  (`IntegralExtension`), generic-root theorem (`GenericKummer`), finite-étale
  Kummer theorem (`KummerEtale`), restricted local going-up (`LocalGoingUp`);
  plus the value-group computation and the local Kummer model in `Kummer.lean`.
* **Conditional** (`RequestProject/Conditional/`): `tame_going_up_from_global_
  purity_inputs` (purity / pro-étale / smoothness-descent / EP-descent inputs).
  The abstract scaffold files `Framework`, `Bridge`, `Tensors`, `Descent`,
  `Main` carry the paper's deep geometric assertions as honest named hypotheses
  (conditional); `AffineDescent` proves the integrality core.
* **Open** (`RequestProject/Open/`): noncompact `D_l^ℍ` component lifting,
  §4.3.10 tensor reductivity, §5.4 filtered-crystal fixed points, good Hodge
  covers.  Nothing in `Open` is used by `Verified`.

## I4.5 Missing Mathlib infrastructure (deliverable §14)

* No packaged "generic Kummer root ⇒ exponent zero" or "Kummer extension of a DVR
  ⇒ ramification index `ℓ/gcd`" lemma; built here from `IsIntegrallyClosed`,
  `IsDiscreteValuationRing.addVal`, and the value-group model.
* Étaleness of `AdjoinRoot (X^ℓ - C u)` is obtained via `StandardEtalePair`
  (present in Mathlib) plus a hand-built algebra isomorphism; there is no direct
  "monic separable ⇒ `AdjoinRoot` étale" lemma in the form needed here.
* Integral canonical models / healthy-EP schemes / abelian schemes; reductive
  group schemes over `ℤ_p`, schematic closures in `GSp`, integral Killing forms
  (§§3.1.6, 4.3.10); filtered `F`-crystals, divided-power algebras, flag-variety
  tangent space `≅ 𝔤/𝔭` (§§5.2.1, 5.4) — all absent, modeled abstractly.

# Coverage report and audit — Vasiu integral-model scaffold

# ============================================================
# Iteration 3 — the §6.8.1 local Kummer valuation slice
# ============================================================

## I3.0 Build / versions

* Toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`).
* Mathlib: `v4.28.0` (`lakefile.toml`).
* `lake build` succeeds for all `RequestProject.*` modules; the tree is
  `sorry`-free and axiom-free.
* `kummer_specialization_forces_exponent_zero` verifies with exactly
  `propext`, `Classical.choice`, `Quot.sound`.

## I3.1 Deliverable 8 — the forbidden hypothesis is gone from the verified path

The hypothesis

```lean
lift_unramified : ∀ x, LiftsToCover x → UnramifiedAt x
```

has been **deleted** from `Kummer.no_vertical_ramification`, `tame_going_up`, and
`preabelian_conditional`.  In its place, component lifting supplies an *actual
DVR-valued root* `b` of the local Kummer equation `bᐟ = u·π^(expoAt x)`, and
unramifiedness (`a = 0`) is **proved** via
`Verified.kummer_specialization_forces_exponent_zero`.

## I3.2 Source map — new theorems → `Va2_2003.tex`

| Lean declaration (`RequestProject/…`) | `Va2_2003.tex` source | Content |
|---|---|---|
| `Verified.kummer_addVal_relation` | §6.8.1 proof (valuation step) | `ℓ·v(b) = a` |
| `Verified.kummer_specialization_forces_exponent_zero` | §6.8.1 Lemma (core) | DVR-valued root `⇒ a = 0` |
| `Verified.no_dvr_root_of_pos_exponent` | §6.8.1 ("no surjection `R₁ ↠ V₀`") | no root for `0 < a < ℓ` |
| `Verified.no_sqrt_unit_mul_uniformizer` | §6.8.1 (`x² = z`, `z = p·z₁`) | quadratic test `b² = u·π` impossible |
| `Verified.kummerPoly`, `root_of_algHom`, `kummer_algebra_map_forces_exponent_zero` | §6.8.1 (Kummer extension `Rᐟ`) | algebra-map reformulation |
| `Kummer.LocalKummerData` (DVR-carrying) | §6.8.1 setup (`V₀`, `π = p`) | local datum over a DVR |
| `Kummer.component_lift_forces_zero_exponent` | §6.8.1 + remark (solvable→Kummer) | component root `⇒ aC = 0` |
| `Kummer.no_vertical_ramification` | §6.8.1 Lemma (conclusion) | CL `⇒` no vertical ramification |
| `Kummer.ramificationIndex_eq_one_iff` | §6.8.1 (unramified ⇔ trivial exponent) | `a = 0 ⇔` index `1` |

## I3.3 Dependency diagram (deliverable 5)

The restricted going-up theorem invokes the new Kummer specialization theorem:

```
  Main.preabelian_conditional
        │
        ▼
  GoingUp.tame_going_up
        │  (CL with actual roots)
        ▼
  Kummer.no_vertical_ramification
        │
        ▼
  Kummer.LocalKummerData.expoAt_eq_zero_of_root
        │
        ▼
  Verified.kummer_specialization_forces_exponent_zero   ◄── the §6.8.1 core
        │            (uses IsDiscreteValuationRing.addVal)
        ├── Verified.kummer_addVal_relation
        └── (a = 0)  ─►  Kummer.ramificationIndex_eq_one_iff  ─►  index = 1

  Verified.kummer_algebra_map_forces_exponent_zero
        └── Verified.root_of_algHom ─► Verified.kummer_specialization_forces_exponent_zero
```

Auditable by searching the source tree for
`kummer_specialization_forces_exponent_zero` (referenced from `Kummer.lean`,
`Examples.lean`, and transitively by `GoingUp.lean` / `Main.lean`).

## I3.4 Coverage table (deliverable 6)

Status: **P** proved (concrete); **PF** partially formalized (genuine core
proved, geometric remainder assumed); **C** conditional (inputs are explicit
hypotheses); **O** open (precise statement only, in `Open/`); **U** untouched.

| Row | Status | Where / notes |
|---|---|---|
| valuation Kummer argument | **P** | `Verified.kummer_specialization_forces_exponent_zero` (+ `kummer_addVal_relation`, quadratic case), over any `IsDiscreteValuationRing`, non-vacuous over `ℤ_[5]`. |
| quotient-algebra specialization | **P** | `Verified.kummer_algebra_map_forces_exponent_zero` via `AdjoinRoot` universal property. |
| component lifting (local core) | **PF** | `Kummer.component_lift_forces_zero_exponent`, `no_vertical_ramification` proved from actual roots; the *global* existence of lifts on each component stays a hypothesis (`hCL`), and the noncompact `D_l^ℍ` case is `Open`. |
| cyclic tower reduction (solvable→prime Kummer) | **C** | permitted assumption; the reduction to prime-degree stages is not formalized (Va2 §6.8.1 remark). |
| purity of branch locus | **C** | enters as geometric input `smooth_of_unramified` / purity hypotheses. |
| finite étaleness (no codim-1 ram ⇒ finite étale) | **C** | geometric input, keyed on proved unramifiedness. |
| smoothness descent | **C** | `Descent.free_quotient` / `downward_descent` hypotheses; affine core `AffineDescent.fixedSubring_isIntegral` proved. |
| extension-property descent | **C** | `ep_of_unramified` / descent hypotheses. |
| normalization bridge (§§5.2.1, 5.3.4) | **U/O** | not started this iteration; secondary target. |
| derived-plus-centre closure (§3.1.6) | **C** | affine finite-group integrality proved (`AffineDescent`); reductive-quotient smoothness is a tertiary target, not attempted. |

## I3.5 Missing Mathlib infrastructure encountered (deliverable 9)

* No packaged "Kummer extension of a DVR ⇒ ramification index `ℓ/gcd`" lemma;
  built here from `IsDiscreteValuationRing.addVal` + the value-group model.
* Reductive group schemes over `ℤ_p`, schematic closures in `GSp`, integral
  Killing forms (§§3.1.6, 4.3.10) — absent.
* Filtered `F`-crystals, divided-power algebras, flag-variety tangent space
  `≅ 𝔤/𝔭` (§§5.2.1, 5.4) — absent.
* Integral canonical models / healthy-EP schemes / abelian schemes — absent,
  modeled abstractly.

# ============================================================
# Iteration 2 (retained below)
# ============================================================

## 0. Build / versions

* Toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`).
* Mathlib: `v4.28.0` (`lakefile.toml`, `rev = "v4.28.0"`).
* `lake build` succeeds (all `RequestProject.*` modules); the tree is
  `sorry`-free and axiom-free (only `propext`, `Classical.choice`, `Quot.sound`;
  the purely computational lemmas use fewer).

## 1. Audit: where a major conclusion is (still) an arbitrary `Prop`

The following declarations model a manuscript assertion by an abstract `Prop`
parameter (or an implication between such). These are the honest "conditional"
inputs, retained from iteration 1 except where noted.

| Declaration | File | Manuscript assertion |
|---|---|---|
| `IsICM` (smooth/ep/gen fields over abstract `Sch`) | Framework | Def. `def:icm` (integral canonical model) |
| `HasEP`, `HealthyRegular` | Framework | §2.2 extension property / healthy regular |
| `PurityForAbelianSchemes`, `BaseChangeProEtaleInvariance` | Bridge | §2.3 purity & pro-étale invariance |
| `BridgeOutput`, `TangentMapIso`, `CompletedLocalIso`, `FormalSmoothnessFromAdmissible` | Bridge | §5–6 crystalline bridge, tangent map, completed local ring |
| `AdmissibleAtP` (`IntegrallyReductiveOverZp` clause), `LieRecovery`, `ToricTensors` | Tensors | §3 admissible tensors, Lie recovery, toric tensors |
| `free_quotient` / `downward_descent` descent hypotheses | Descent | §7 smoothness/EP descent |
| `GoodHodgeCover`, `RelativePELEmbedding` | Descent | §7.3 good Hodge cover / relative PEL |
| `ProperCaseGivesCL`, `LargePrimeGivesCL` | GoingUp | §8.2 inputs for (CL) |
| `smooth_of_unramified`, `ep_of_unramified` in `tame_going_up` | GoingUp | §8.1 purity/pro-étale invariance (now keyed on *proved* unramifiedness) |

## 2. Audit item 4: is the Kummer arithmetic lemma used by `tame_going_up`?

* **Iteration 1:** *No.* `tame_going_up` derived `Smooth`/`HasEP` from the opaque
  hypotheses `smooth_of_cl`/`ep_of_cl`; the elementary lemma
  `kummer_ramification_trivial_iff` was proved but *not* on the dependency path
  of `tame_going_up`.
* **This iteration:** *Yes.* `tame_going_up` now calls
  `Kummer.no_vertical_ramification`, whose proof invokes
  `Kummer.ramificationIndex_eq_one_iff` (in turn built on the value-group
  computation `ramificationIndex_eq`). This is verified end-to-end by the
  concrete instantiation in `RequestProject/Examples.lean`.

## 3. Coverage matrix

Status legend: **P** = formally proved (concrete objects); **PF** = partially
formalized (genuine core proved, geometric remainder assumed); **C** =
conditional (nonformalized inputs are explicit hypotheses); **U** = untouched.

| Row | Status | Notes |
|---|---|---|
| reductive tensor families | C | `AdmissibleAtP` combines an abstract integral-reductivity `Prop` with a self-dual clause and the degree bound; `degree_four_le_bound` is proved. Reductivity of the schematic closure remains an input. |
| derived-plus-centre closure | C | `admissible_for_hodge` is a genuine assembly, but "almost-direct product is reductive" (`combined_reductive`) is a hypothesis. The finite central kernel is not yet a concrete object. |
| divided-power / normalization bridge | C | `BridgeOutput`, `TangentMapIso`, `CompletedLocalIso` are named implications; no concrete rings yet. Priority-4 normalization-extension investigation not started. |
| tangent-space calculation | C | `TangentMapIso` named; the `𝔤/𝔭` linear-algebra identification (Priority 5) is untouched. |
| finite central quotient descent | PF | Affine core proved: `AffineDescent.fixedSubring_isIntegral` (B integral over `B^Δ`, `Δ` finite). Étaleness/smoothness descent and the global scheme quotient remain inputs (`free_quotient`, `downward_descent`). |
| good Hodge covers | C | `GoodHodgeCover` is a named three-part conjunction (Priority 7). No single Dynkin case constructed yet. |
| tame going-up | PF | Kummer ramification core fully proved (`Kummer.*`); `tame_going_up` proves (CL) ⇒ no vertical ramification and consumes only purity/pro-étale inputs keyed on unramifiedness. |
| noncompact `D_l^ℍ` component lifting | U | Explicit open item; `ProperCaseGivesCL` / `LargePrimeGivesCL` remain the cited inputs, exactly as the source stars them. |

## 4. New theorems over concrete objects (this iteration)

* `Kummer.ramificationIndex_eq` — ramification index `= ℓ / gcd(ℓ, a)` as a
  value-group subgroup index in `ℤ`.
* `Kummer.ramificationIndex_eq_one_iff`, `Kummer.one_lt_ramificationIndex` — the
  ramification criteria.
* `Kummer.ramificationIndex_eq_addOrderOf` — index as an additive order.
* `Kummer.no_vertical_ramification` — component lifting ⇒ everywhere unramified.
* `AffineDescent.fixedSubring_isIntegral` — `B` integral over `B^G`, `G` finite.

These are the concrete replacements requested in deliverable 6; deliverable 7
(invocation by the main chain) is witnessed in `RequestProject/Examples.lean` and
by `Main.preabelian_conditional → GoingUp.tame_going_up → Kummer.*`.

## 5. Missing Mathlib infrastructure encountered

* Integral canonical models, healthy/EP schemes, abelian schemes, crystalline
  cohomology, filtered `F`-crystals, divided-power algebras — absent; modeled
  abstractly.
* Reductive group schemes over `ℤ_p`, schematic closures in `GSp`, Chevalley
  root data, integral Killing forms — absent (Priorities 1, 6).
* Ramification index of an explicit ring/valuation extension as first-class API:
  Mathlib has `Valuation`, `AddSubgroup.relIndex`, `Int.index_zmultiples`,
  `ZMod.addOrderOf_coe`, `span_gcd`, `Algebra.IsInvariant.isIntegral`, all of
  which we used; but there is no packaged "Kummer extension of a DVR ⇒
  ramification index `ℓ/gcd`" lemma, which is why we built the value-group model
  in `Kummer.lean`.
* Flag-variety tangent space `≅ 𝔤/𝔭` for algebraic groups (Priority 5) — not
  available in the form needed.

## 6. Scope statement

This iteration does **not** claim Vasiu's program is formalized. It claims only
the specific new statements Lean now verifies, chiefly the vertical slice

> concrete Kummer extension ⇒ ramification criterion ⇒ component-lifting
> criterion ⇒ a restricted (local) going-up theorem,

together with the affine descent integrality core. All deeper geometric
assertions remain explicit, precisely-stated hypotheses.


---
## Iteration 11 update
- Sectioned quadratic stage: Stage C completed. `sectioned_quadratic_normalization_isEtale`
  is PROVED and imported by `Main`. The Phase-I acceptance criterion
  (actual sectioned quadratic normalization ⟹ E/R finite étale) is met.
- Finite 2-group tower (Phase II §7–8, §10): `TwoGroupTower` verified with derived
  monotonicity/endpoints/order-two quotient. §9 (section restriction), §11
  (module-finiteness of intermediate invariant rings), and Phases III–V remain open.

## Iteration 13 coverage delta
- Phase I §5–§8 / addendum §5 (adjacent quotient action + fixed-ring identity): VERIFIED.
- Phase II §11 (adjacent integrality): VERIFIED. §12 (domain): VERIFIED; (normality): OPEN.
- Phase II §13 (fraction-field fixed field), Phase III–VII: OPEN.

## Completed-local conditional progress (2026-07-15)

Covered: completed quotient action; tame invariant base change; invariant-idempotent factor transitivity; order-two factor-count dichotomy; split and trivial-action factor equivalences and étaleness.
Not yet covered: equivariant completed normalization, fixed-base completed stage tower, selected-factor transition maps, first bad stage, horizontal parity at that stage, and final conditional completed-cover theorem.

## Bottom-base transport and horizontal-localization status (2026-07-18)

`Conditional/BottomBaseTransport.lean` now verifies the complete Prompt 1
fraction-field base transport, including map compatibility, square-equation and
adjoin-generation transport, and least-bad-stage extraction of genuine
bottom-base `QuadraticGenericFiberData`.

The declarations based on `ActualHeightOneQuadraticLocalizationInput` remain
**deprecated conditional wrappers**, not source-derived horizontal
localization: that input already supplies the adjusted root, unit, square
equation, local prime facts, and étaleness. The principal actual completed-local
theorem remains uncovered pending genuine odd UFD localization, normality
pullback, and localized tame-invariant/selected-factor propagation. See
`HORIZONTAL_LOCALIZATION_DEPENDENCY_AUDIT.md`.

## 2026-07 local-étaleness correction

`Verified.EtaleAtPrime` now means Mathlib's scheme-theoretic `Algebra.IsEtaleAt`.
The former stronger `Algebra.Etale A_p B_q` condition is retained only as
`StrongEtaleLocalRingMap`; it is not used to define the branch locus. See
`ETALE_AT_PRIME_REFACTOR_REPORT.md` and `LOCAL_ETALE_NOTION_AUDIT.md`.

## Localized products and fixed rings (2026-07-21)

- Localized actual product decomposition: **proved**.
- Actual selected-coordinate formula: **proved**.
- Selected-factor étaleness away from the uniformizer: **proved**.
- Localized actual group action and formulas: **proved**.
- Localization/fixed-algebra identity: **narrow external interface retained**.
- Application to raw adjacent stages: **blocked by missing injectivity/order-invertibility data**.
- Reverse propagation and actual principal theorem: **not asserted**.

## Supersession notice — 2026-07-22

Earlier statements that actual one-step descent, reverse étale-away propagation, or the source-derived completed local theorem were blocked are superseded. `ActualEtaleAwayPropagation.lean` proves propagation through all raw stages and actual selected factors, and `SourceDerivedCompletedLocalTheorem.lean` proves `sectioned_finite_twoGroup_completedCover_isEtale_actual`. The narrow standard product and invariant packages remain explicit inputs; construction of the geometric GST raw tower remains outside this result.


## Preferred Witt-density finite-level route (2026-07-22)

The Kummer component surrogate is superseded as the preferred route. The current chain is: Witt reduction density → a Witt point on every special-fibre component → genuine completed tower data → completed selected cover étale → faithful-flat descent → Galois propagation at the reduction point → integral going-up → generalization in the open étale locus → vertical generic branches étale → purity → finite étale finite-level cover. See `RequestProject/Conditional/GSTFiniteLevelFromWittDensity.lean` and `GST_FINITE_LEVEL_FROM_WITT_DENSITY_REPORT.md`. The remaining explicit geometric input constructs `WittLiftToCoverData`; it does not return an étaleness conclusion.


## Frozen source-derived finite-level GST kernel (2026-07-24)

The preferred finite-level boundary is now `gst_preabelian_finiteLevel_sourceDerived`.
`CanonicalWittLiftGeometry.toWittLiftToCoverData` constructs the canonical adapter
internally from primitive lift geometry, the global `TwoGroupTower`, and
`D.toFiniteGroupQuotientData`; oddness over `A` is derived from `IsUnit (2 : V)`.
The raw completed tower and terminal raw comparison are therefore no longer
caller-supplied.  The old arbitrary-adapter theorem remains only as historical
compatibility.  See `MINIMAL_GST_KERNEL_FINAL_AUDIT.md` for the classified
dependency boundary.

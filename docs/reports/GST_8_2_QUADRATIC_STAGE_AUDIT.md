# Quadratic-stage audit — iteration 10 update

## Status of the quadratic square-class row (protocol §15)

| Substep                                     | Status   | Declaration |
| ------------------------------------------- | -------- | ----------- |
| Integral UFD square-class lemma             | Verified | `Verified.quadratic_squareclass_normalForm` |
| Fraction-field denominator clearing         | Verified | `Verified.fractionRing_squareRepresentative` |
| Actual quadratic generic fibre              | Verified (data) | `Verified.QuadraticGenericFiberData`, `fractionField_quadratic_squareclass_normalForm` |
| Root pulled into normalization              | Verified | `Verified.exists_adjustedRoot`, `Verified.adjustedRoot_mem_normalization` |
| Section eliminates vertical class           | Verified | `Verified.ActualSectionedQuadraticNormalizationData.section_rules_out_vertical_squareclass` |
| Unit class gives finite étale normalization | Open     | `OpenTargets.sectioned_quadratic_normalization_isEtale_conjecture` |

The main acceptance target (protocol §18) is verified:
`Verified.ActualSectionedQuadraticNormalizationData.sectioned_quadratic_squareclass_is_unramified`
— from actual generic quadratic + normalization data, a section `E → V` forces
the generic square class into the unit class `z ∼ u`, i.e. the vertical class
`π·u` is impossible.

For every declaration we distinguish:

* **stated target** — the `Prop`-valued conjectures in
  `Open/SectionedQuadraticTargets.lean`
  (`sectioned_quadratic_normalization_isEtale_conjecture`);
* **structured conditional input** — the data structures
  `QuadraticGenericFiberData`, `ActualSectionedQuadraticNormalizationData`
  (hypotheses, not claims);
* **verified theorem** — the six proved lemmas of the row above plus
  `sectioned_quadratic_squareclass_is_unramified`;
* **theorem actually invoked downstream** — `quadratic_squareclass_normalForm`
  and `sectioned_second_case_contradiction` feed
  `fractionField_quadratic_squareclass_normalForm` /
  `section_rules_out_vertical_squareclass`, which feed
  `sectioned_quadratic_squareclass_is_unramified` (the main target).  The invariant-ring
  transitivity chain (`primes_transitive_of_fixedRing` → … → `all_branches_etale_of_one`)
  is invoked by `Conditional/GSTFiniteLevel.lean`.

---

# Quadratic-stage audit — iteration 9 update

## What is now PROVED (Va2 Lemma 6.8.1, quadratic stage)

* **Stage A (square-class normal form)** — `Verified.quadratic_squareclass_normalForm`.
  Over a UFD `R`, prime `π`, `z ≠ 0`, with every prime `q` not associate to `π`
  having even multiplicity in `z`, one has `z = u·s²` or `z = π·u·s²`
  (`u : Rˣ`). Derived via `normalizedFactors` + `emultiplicity_eq_count_normalizedFactors`,
  the pairing helper `even_counts_prod_isSquare`, and the π-part collector
  `prod_eq_pow_mul_unit_of_forall_assoc`. The Kummer normal form is **derived,
  not assumed**.
* **Stage B (section contradiction)** — `Verified.sectioned_second_case_contradiction`.
  In a DVR `V` there is no `b` with `b² = π·u` (`u` a unit); corollary of the
  verified `no_sqrt_unit_mul_uniformizer` (parity of the valuation). This
  eliminates the `z = π·u` branch once a section produces such a `b` in `V`.

## What remains (honest scope)

* **Stage C (power-series instantiation)** `R = V[[x₁,…,x_d]]`: the concrete UFD /
  integrally-closed instance and the "even valuations away from `(π)`" input from
  generic étaleness are not yet assembled.
* The full deduction `SectionedQuadraticNormalizationData ⟹ Algebra.Etale R E`
  (`Verified.SectionedQuadraticNormalizationEtale`, an honest `Prop` interface):
  identifying `E[1/π]/R[1/π]` with `K(√z)`, the étale case `z = u`, and the
  section reduction to Stage B are still to be wired.

## Deliverable 11 — ledger of the algebraic tower needed next

For a finite 2-group `G` acting on `B` with `A = B^G` (from `FiniteGroupQuotientData`)
and the index-two subnormal series `G = G₀ ▷ ⋯ ▷ Gₙ = 1`
(`finite_twoGroup_has_indexTwo_subnormalSeries`):

1. `Aᵢ := FixedPoints.subring B Gᵢ` (invariant subalgebras); `A₀ = A`, `Aₙ = B`.
2. `Aᵢ ⊆ Aᵢ₊₁` finite; each stage `Aᵢ₊₁/Aᵢ` generically degree ≤ 2, quadratic
   Galois when nontrivial (`Gᵢ/Gᵢ₊₁ ≅ ℤ/2`).
3. a section `B → V` restricts to compatible sections `Aᵢ → V`.
4. first-non-étale-stage argument: apply `sectioned_quadratic_normalization_isEtale`
   at the first quadratic stage that is non-étale to reach a contradiction.

These are the objects for the *next* iteration; the group-series input (step 1's
indexing) is already proved.

## Deliverable 12 — exact call sites of the new theorems

* `primes_transitive_of_fixedRing` ← used by `FiniteGaloisAlgebraData.primes_transitive`
  ← used by `all_branches_etale_of_one` (`GaloisPropagation.lean`)
  ← used by `allVerticalBranchesEtale_of_galois_and_oneKummerLift`
    (`Conditional/ComponentwiseKummerInput.lean`)
  ← used by `gst_preabelian_finiteLevel_conditional` (`Conditional/GSTFiniteLevel.lean`).
* `quadratic_squareclass_normalForm`, `sectioned_second_case_contradiction`:
  the Stage A/Stage B inputs to the (still-interface) `SectionedQuadraticNormalizationEtale`.
* `finite_twoGroup_has_indexTwo_subnormalSeries`: input to the tower ledger above
  (consumed in the next iteration).

---

# Audit: the quadratic-stage reduction in `GST` Corollary 8.2.3 (protocol §12)

This file re-audits the group-theoretic step by which Vasiu / `GST` obtain a
*quadratic ramified stage* from the pro-2 Galois structure of the cover, and
records precisely which distinctions must be kept separate.  It corrects an
earlier over-quick claim.

## The earlier over-quick claim (rejected)

A previous audit asserted, in effect:

> A nontrivial inertia subgroup in a finite 2-group has an order-2 quotient,
> hence an intermediate quadratic extension `A ⊂ B' ⊂ B` ramified at the selected
> prime.

This inference is **too quick** and is not used anywhere in the verified code.
An order-2 quotient of the *inertia subgroup* need not extend to an order-2
quotient of the *whole* deck group that stays nontrivial on inertia, so it does
not by itself produce an intermediate extension *over `A`* that is ramified at the
selected prime.  The distinctions below must be tracked explicitly.

## Distinctions that must be kept separate

1. **A quotient of the inertia subgroup** `I ≤ G` at the selected height-one
   prime.  Being nontrivial on `I` is a *local* statement.
2. **A quotient of the global deck group** `G`.  A composition-series quotient of
   `G` of order 2 need not restrict nontrivially to `I`.
3. **An intermediate extension over `A`** (a subgroup `H ≤ G` with `A ⊆ B^H ⊆ B`).
   Ramification of `B^H/A` at the prime is governed by `H ∩ I`, not by `H` alone.
4. **An intermediate extension over the inertia fixed field** (after replacing the
   base by the fixed field of `I`, or by a strict henselization / Witt-vector
   local branch).  Only here does "the previous stage is trivial / finite étale"
   become available.
5. **The local stage after strict henselization**, where the residue extension is
   trivial and the ramified quadratic sub-extension acquires a section, enabling
   the local quadratic Kummer obstruction
   (`Verified.no_sqrt_unit_mul_uniformizer` / the exponent-zero theorems).

## The corrected source argument (as invoked, not yet formalized)

1. choose a finite 2-group quotient of the profinite cover;
2. choose a composition series with successive quotient of order 2;
3. locate the first stage that ceases to be étale;
4. the previous local stage is finite étale;
5. after passing to the selected strictly-henselian / Witt-vector local branch,
   that previous stage becomes trivial;
6. the next stage is a quadratic *ramified* extension with a section;
7. apply the local quadratic contradiction
   (`b² = u·π` impossible in a DVR, `Verified.no_sqrt_unit_mul_uniformizer`).

## Status in this repository

* **Proved (this iteration):** the *invariance* facts that are safe group theory —
  an `A`-algebra automorphism preserves étaleness at a prime
  (`Verified.etaleAtPrime_primeTransform`); Galois-conjugate primes have
  equivalent localizations (`Verified.locAlgEquiv`); transitivity turns one étale
  branch into all branches (`Verified.all_branches_etale_of_one`).  These require
  only a genuine `A`-linear action, **not** a 2-group structure.
* **Proved (earlier):** the local quadratic obstruction
  (`Verified.no_sqrt_unit_mul_uniformizer`) and the general exponent-zero /
  finite-étale Kummer theorems.
* **Open (next iteration):** the existence of the quadratic ramified stage — steps
  1–6 above — including inertia theory and the pro-2 composition-series argument.
  These are recorded as precise `Open` structures, never as `sorry` or `axiom`.

The quadratic-stage reduction is deliberately **not** claimed here; only the safe
invariance/transitivity group theory is formalized this iteration, exactly as
protocol §13 requires.


---
## Iteration 11 update
**Stage C (E ⟹ finite étale) — now PROVED.**  `sectioned_quadratic_normalization_isEtale`
(`Verified/SectionedQuadraticEtale.lean`) closes the sectioned quadratic stage:
from `ActualSectionedQuadraticNormalizationData` and `2 ∈ Rˣ`, `Algebra.Etale R E`.
Substep table:
- unit square class `z ∼ u` — was already verified (`sectioned_quadratic_squareclass_is_unramified`);
- adjusted integral generator `e ∈ E`, `e² = u`, generating the generic fibre — `exists_unit_squareRoot` (PROVED);
- trivial component `R ≃ E` — `caseA_algebraMap_surjective` (PROVED);
- nontrivial component `R[T]/(T²−u) ≃ E` (Route A) — `adjoinRoot_liftHom_injective` + `adjoin_singleton_eq_top_of_normal` (PROVED);
- `R[T]/(T²−u)` finite étale — `kummerAlgebra_isEtale_of_exponent_zero` (already verified);
- integral-closure descent `R[e] = E` — via `minpoly_frac_eq_quad` and `coords_mem_range` (PROVED).
The Stage-C route actually used is **Route A (direct algebra equivalence)** with an
integral-closure descent for surjectivity, not a full normalization library.

## 2026-07-15 upstream update

The order-two upstream algebra now proves invariant base change, factor transitivity by orbit idempotents, the one/two factor count, and the split/trivial factor conclusions. The existing verified `sectioned_quadratic_normalization_isEtale` has not yet been invoked in a first-bad-stage argument because equivariant completed-normalization comparison and the fixed-base completed stage tower remain to be constructed.

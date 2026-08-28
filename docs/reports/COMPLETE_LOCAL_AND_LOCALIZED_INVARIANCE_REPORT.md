# Round: two isolated standard inputs become theorems

This round removes two named hypotheses from the repository.  Both were *isolated
standard inputs*: statements of pure commutative algebra that earlier rounds had
extracted from the source and carried as `Prop`-valued packages because the pinned
Mathlib does not provide them.  Both are now proved, with no `sorry`, no `axiom`, and
only `propext`, `Classical.choice`, `Quot.sound` in their axiom closure.

Nothing about Target M changes: no endpoint here is a theorem about actual Shimura
varieties.  What changes is that two of the inputs those endpoints consume are no longer
assumptions.

## 1. The Cohen/Nakayama complete-local surjectivity input

Source item: equation (6.4) in Proposition `prop:completed-local`, §6.2 of
`Vasiu_integral_models_streamlined.tex`, where the source invokes Cohen's structure
theorem / Nakayama to conclude that `θ` is surjective.

Previously isolated as `VasiuICM.CompleteLocalTangentSurjectivityPackage`
(`RequestProject/Conditional/CompleteLocalTangentSurjectivity.lean`), and consumed under
the name `Cohen` by every completed-local wrapper of `RequestProject/Bridge.lean`.

New module `RequestProject/Verified/CompleteLocalNakayamaSurjectivity.lean`:

* `VasiuICM.CompleteLocal.maximalIdeal_le_map_of_cotangent` — Nakayama's lemma
  (`Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson` with `J = ⊥`) turns surjectivity
  of the cotangent map into `m_S ≤ m_R S`;
* `VasiuICM.CompleteLocal.exists_sub_mem_map_of_residue` — residue-field surjectivity then
  gives: every `s ∈ S` differs from the image of an element of `R` by an element of
  `m_R S`;
* `VasiuICM.CompleteLocal.exists_sub_mem_map_mul` — the approximation step, proved by
  span induction on `J S`: every element of `J S` is the image of an element of `J`
  modulo `(J m_R) S`;
* `VasiuICM.CompleteLocal.surjective_of_approximation` — `IsPrecomplete` of the source
  turns the approximations into a limit, `IsHausdorff` of the target identifies it;
* `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent` — **the theorem**: a
  local homomorphism of Noetherian local rings, with the source `m_R`-adically complete
  and the target `m_S`-adically separated, surjective on residue fields and on cotangent
  spaces, is surjective.  Noetherianity of the *source* is not needed;
* `VasiuICM.completeLocalTangentSurjectivityPackage` — the package, discharged.

Payoff, in `RequestProject/Verified/CompletedLocalEquivUnconditional.lean`: the
completed-local equivalence wrappers of `Bridge.lean` (`completedLocal_equiv`, and the
cotangent, Lie-tangent, Kodaira–Spencer and two-tier comparison forms) and the local
formal-smoothness conclusion now exist in versions that do **not** take the Cohen package
as an argument.  Their other hypotheses are unchanged; in particular
`CompletedLocalSmoothnessCriterionPackage` is still an isolated input.

Guards: `RequestProject/Audit/CompleteLocalNakayamaGuards.lean`.

## 2. Localization commutes with invariants of a finite group action

Source items: the localized descent steps of §7 (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`), where a finite group action is localized before the quotient is
formed.

Previously isolated as `VasiuICM.Conditional.LocalizationTameInvariantPackage`
(`RequestProject/Conditional/LocalizedTameInvariant.lean`) and consumed, under the name
`Linv`, by the étale-away propagation modules, the Witt-lift adapters and the
source-derived completed local theorem.  The repository already had
`VasiuICM.Verified.isInvariant_localization`, but only for an integral domain `B` with the
denominators non-zero-divisors, which does not cover the package.

New module `RequestProject/Verified/LocalizedTameInvariantUnconditional.lean`:

* `VasiuICM.Verified.isInvariant_localizedAdjacentAction` — **the theorem**, in the exact
  shape the project uses (principal localizations, the project's
  `localizedAdjacentAction`), with no domain, flatness or non-zero-divisor hypothesis.
  Proof: a fixed element is `b / f(s)^n`; each `g` gives an exponent `k g` with
  `f(s)^{k g} (g·b) = f(s)^{k g} b`; finiteness of `G` gives one exponent `K` that works
  for all `g`, so `f(s)^K b` is genuinely fixed, hence comes from `A`, and dividing back
  by `f(s)^{n+K}` exhibits the element as coming from `A_s`;
* `VasiuICM.Verified.localizationTameInvariantPackage` — the package, discharged;
* `VasiuICM.Verified.localization_fixedSubalgebra_equiv_unconditional` — the project's
  consumer without its package argument.

Payoff, in `RequestProject/Verified/SourceDerivedCompletedLocalUnconditional.lean`:
`VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_unconditional` is the
source-derived completed local theorem with `Linv` removed.  Its remaining hypotheses —
the strict-henselian étale local triviality package, the tame finite étale invariant
package, the finite-product localization and étale-factor packages, and the final raw
stage input — are unchanged.

Guards: `RequestProject/Audit/LocalizedTameInvariantGuards.lean`.

## Honest scope

* The completed-local smoothness criterion (`CompletedLocalSmoothnessCriterionPackage`)
  and the tame finite étale invariant package (`TameFiniteEtaleInvariantPackage`) remain
  isolated inputs; so do the crystalline-side gaps recorded in `MATHLIB_GAPS.md`
  (effectivity of fppf descent for affine morphisms; descent of finite presentation along
  a faithfully flat tower).
* Target M (actual Shimura-theoretic instantiation) is unchanged: **open**.

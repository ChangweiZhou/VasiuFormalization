import Mathlib.Order.BourbakiWitt
import Mathlib.Order.KrullDimension
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Topology.NoetherianSpace

/-!
# Noetherian-topology lemmas: density versus components (protocol §16, Foundations)

This file collects the **abstract Noetherian topological** lemmas underlying the
density-versus-component argument.  They are genuinely proved, general-purpose
statements about an arbitrary Noetherian topological space — **not** finite-cover
geometry — and are relocated here (protocol §16) so their names no longer overstate
their content.

## Status (protocol §1)

> The density-versus-component contradiction has been verified in an abstract
> Noetherian topological space.

These lemmas do **not** establish the finite-level density–purity theorem of
`GST`; the concrete finite-cover argument lives in `RequestProject/Verified/`
(`AffineEtaleLocus`, `LocalKummerPresentation`, `VerticalHeightOne`,
`FiniteCoverElimination`).

## Contents (no `sorry`, no new axioms)

* `dense_meets_irreducibleComponent` — in a Noetherian space, a dense subset meets
  every irreducible component.
* `PureBadLocusTopologicalData` — a *topological proxy*: an abstract predicate
  `Good : Y → Prop` on a space `Y` whose *bad locus* `{y | ¬ Good y}` is closed
  and, if nonempty, contains a whole irreducible component.  This is **not** a
  finite cover; it contains no morphism and no algebraic étaleness.  The bad locus
  is *defined* by the formula `{y | ¬ Good y}` — there is no `branch_eq` field.
* `badLocus_eq_empty_of_dense_goodLocus` / `good_of_dense_goodLocus` — the abstract
  density-versus-component contradiction: a dense good locus forces the bad locus
  to be empty.
* `IsXkComponent`, `verticalCodimOne_isXkComponent` — the abstract codimension-one
  bridge lemma phrased for `IrreducibleCloseds`.
-/

open TopologicalSpace Set Order

namespace VasiuICM.Foundations

/-! ## 1. Density meets every irreducible component -/

/-- **Density meets every irreducible component.**

In a Noetherian topological space `Y`, a dense subset `U` meets **every**
irreducible component `C`.  In the Noetherian setting there are finitely many
components, and `(⋃ other components)ᶜ` is a nonempty open subset of `C`; density
forces `U` to meet it. -/
theorem dense_meets_irreducibleComponent {Y : Type*} [TopologicalSpace Y]
    [NoetherianSpace Y] {U : Set Y} (hU : Dense U)
    {C : Set Y} (hC : C ∈ irreducibleComponents Y) :
    (U ∩ C).Nonempty := by
  have hfin : (irreducibleComponents Y).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  set others := ⋃₀ (irreducibleComponents Y \ {C}) with hoth
  have hclosed : IsClosed others := by
    rw [hoth, Set.sUnion_eq_biUnion]
    exact hfin.diff.isClosed_biUnion fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  have hOsub : othersᶜ ⊆ C := by
    have hcl := closure_sUnion_irreducibleComponents_sdiff_singleton hfin C hC
    calc othersᶜ ⊆ closure othersᶜ := subset_closure
      _ = C := hcl
  have hCnotsub : ¬ C ⊆ others := by
    intro hsub
    have hmem : C ∈ irreducibleComponents Y \ {C} :=
      mem_of_subset_sUnion_irreducibleComponents C hC _ hfin.diff Set.diff_subset hsub
    exact (Set.notMem_diff_of_mem (Set.mem_singleton C)) hmem
  have hOne : (othersᶜ).Nonempty := by
    obtain ⟨x, _, hxo⟩ := Set.not_subset.mp hCnotsub
    exact ⟨x, hxo⟩
  obtain ⟨x, hxO, hxU⟩ := hU.inter_open_nonempty _ hclosed.isOpen_compl hOne
  exact ⟨x, hxU, hOsub hxO⟩

/-! ## 2. The abstract density-versus-component contradiction (topological proxy) -/

/-- **Topological proxy: a pure bad locus containing a component** (protocol §2).

An abstract predicate `Good : Y → Prop` on a topological space `Y`, whose *bad
locus* `{y | ¬ Good y}` is closed and, if nonempty, contains a whole irreducible
component.

This is a **topological proxy only**: it contains no finite morphism and no
algebraic étaleness — `Good` is an arbitrary predicate.  It is deliberately *not*
called a finite-cover / purity datum.  The bad locus is defined by the formula
`{y | ¬ Good y}`; there is no `branch_eq` field. -/
structure PureBadLocusTopologicalData (Y : Type*) [TopologicalSpace Y] where
  /-- An arbitrary predicate (the topological proxy for "étale at `y`"). -/
  Good : Y → Prop
  /-- The bad locus `{y | ¬ Good y}` is closed. -/
  isClosed_badLocus : IsClosed {y | ¬ Good y}
  /-- If the bad locus is nonempty it contains a whole irreducible component. -/
  component_of_badLocus :
    {y | ¬ Good y}.Nonempty → ∃ C ∈ irreducibleComponents Y, C ⊆ {y | ¬ Good y}

/-- **Abstract density-versus-component contradiction.**

If the good locus contains a dense set `U`, then the bad locus `{y | ¬ Good y}` is
empty.  If it were nonempty, `component_of_badLocus` would place a whole component
inside it; density (`dense_meets_irreducibleComponent`) then meets that component,
producing a point that is both good and bad — a contradiction. -/
theorem badLocus_eq_empty_of_dense_goodLocus
    {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y]
    (P : PureBadLocusTopologicalData Y) {U : Set Y} (hU : Dense U)
    (hUgood : ∀ ⦃y⦄, y ∈ U → P.Good y) :
    {y | ¬ P.Good y} = ∅ := by
  by_contra h
  obtain ⟨C, hC, hCB⟩ := P.component_of_badLocus (Set.nonempty_iff_ne_empty.mpr h)
  obtain ⟨x, hxU, hxC⟩ := dense_meets_irreducibleComponent hU hC
  exact (hCB hxC) (hUgood hxU)

/-- **A dense good locus makes every point good.**

Consequence of `badLocus_eq_empty_of_dense_goodLocus`: with the abstract purity
proxy `P`, a dense good locus forces `Good y` at every `y`. -/
theorem good_of_dense_goodLocus
    {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y]
    (P : PureBadLocusTopologicalData Y) {U : Set Y} (hU : Dense U)
    (hUgood : ∀ ⦃y⦄, y ∈ U → P.Good y) :
    ∀ y, P.Good y := by
  intro y
  by_contra hy
  have : y ∈ {y | ¬ P.Good y} := hy
  rw [badLocus_eq_empty_of_dense_goodLocus P hU hUgood] at this
  exact this

/-! ## 3. Abstract codimension-one bridge -/

/-- `C` is a **component of `Xk`**: a maximal irreducible closed subset of `X`
contained in `Xk`. -/
def IsXkComponent {X : Type*} [TopologicalSpace X] (Xk : Set X)
    (C : IrreducibleCloseds X) : Prop :=
  (C : Set X) ⊆ Xk ∧ ∀ D : IrreducibleCloseds X, (D : Set X) ⊆ Xk → C ≤ D → D ≤ C

/-- **Abstract codimension-one bridge.**

A codimension-one (`coheight = 1`) irreducible closed subset `Z ⊆ Xk`, contained
in a codimension-one component `C` of `Xk`, equals that component.  Proved by
strict antitonicity of `Order.coheight`.  This is an abstract order/topology
lemma, not scheme geometry. -/
theorem verticalCodimOne_isXkComponent
    {X : Type*} [TopologicalSpace X]
    {Xk : Set X} {Z : IrreducibleCloseds X}
    (hZk : (Z : Set X) ⊆ Xk) (hZcodim : Order.coheight Z = 1)
    (hcomp : ∃ C : IrreducibleCloseds X, Z ≤ C ∧ IsXkComponent Xk C ∧
      Order.coheight C = 1) :
    IsXkComponent Xk Z := by
  obtain ⟨C, hZC, hC, hCcodim⟩ := hcomp
  have hZeqC : Z = C := by
    rcases eq_or_lt_of_le hZC with h | h
    · exact h
    · exfalso
      have hle := Order.coheight_add_one_le h
      rw [hZcodim, hCcodim] at hle
      norm_num at hle
  subst hZeqC
  exact ⟨hZk, hC.2⟩

end VasiuICM.Foundations

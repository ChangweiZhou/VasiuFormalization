# Canonical completed adjacent structure — progress report

This report tracks the multi-prompt round:

1. **Prompt 1 — genuine relative module-finite base change.** COMPLETE.
2. **Prompt 2 — instantiate the exact-carrier construction twice.** PARTIAL
   (§2–§3 complete; §4–§9 remaining, foundations verified).
3. **Prompts 3–5** — not yet started (gated on Prompt 2 completion).

The whole repository builds cleanly and is free of `sorry`/`admit`/`unsafe`/
`implemented_by`.  All new declarations verify with only
`propext, Classical.choice, Quot.sound`.

## Prompt 1 (complete)

The semantic mismatch flagged in the prompt was repaired:

- The theorem previously named `moduleFinite_simultaneousBaseChange` had prose
  claiming the relative statement `Module.Finite B₀ B₁ → Module.Finite C₀ C₁`
  but its actual hypothesis was `[Module.Finite A B₁]`.
- It was **renamed** to `moduleFinite_simultaneousBaseChange_of_baseFinite`, with
  its docstring corrected to state the true hypothesis `[Module.Finite A B₁]`.
- The name `moduleFinite_simultaneousBaseChange` now denotes the **genuine
  relative** theorem with hypothesis `[Module.Finite B₀ B₁]`, proved by the
  elementary finite-generator argument (Prompt 1, route B): a finite
  `B₀`-spanning set `S ⊆ B₁` gives the `C₀`-spanning set `{1 ⊗ s | s ∈ S}` of
  `C₁`, via `(1 ⊗ c) • (a' ⊗ y) = a' ⊗ (c • y)` and `(a' ⊗ 1) • (1 ⊗ y) = a' ⊗ y`
  and `Submodule.span_induction`.  It uses **no** Noetherianity and **no**
  `Module.Finite A B₁`.
- A §3 regression `example` (in `SimultaneousAdjacentBaseChange.lean`) has only
  `[Module.Finite B₀ B₁]` in scope (no `Module.Finite A B₁`, no
  `IsNoetherianRing A`); the genuine theorem elaborates there.

File: `RequestProject/Conditional/SimultaneousAdjacentBaseChange.lean`.

## Prompt 2 §2 — the canonical/honest adjacent-quotient equivalence (complete)

File: `RequestProject/Conditional/CanonicalAdjacentQuotient.lean`.

- `mulEquivOfGroupHEq` — generic transport: a carrier equality `α = β` together
  with `HEq` of the two `Group` structures yields `@MulEquiv α β ga.toMul gb.toMul`
  (`cases h; cases hg; MulEquiv.refl`).
- `canonicalAdjacentQuotientEquiv T i hi : CanonicalAdjacentQuotient T i ≃*
  T.AdjacentQuotient i hi` — the `dif_pos hi` identification of the padded and
  honest quotients.  The `HEq` of group instances is discharged by
  `unfold canonicalAdjacentGroup; simp only [hi, dif_pos, id]; exact cast_heq _ _`.

## Prompt 2 §3 — the in-range canonical global adjacent action (complete)

File: `RequestProject/Conditional/CanonicalCompletedAdjacentAction.lean`.

- `canonicalGlobalAdjacentAction T i hi : CanonicalAdjacentQuotient T i →*
  (T.StageRing (i+1) ≃ₐ[T.StageRing i] T.StageRing (i+1))` — the honest
  `T.adjacentQuotientAlgAction hi` precomposed with `canonicalAdjacentQuotientEquiv`.
- `canonicalGlobalAdjacentAction_apply` — value in terms of the honest action.
- `canonicalGlobalAdjacentAction_fixes_lower` — fixes the image of `A_i`
  (`AlgEquiv.commutes`).

## Prompt 2 §4–§9 — remaining, with verified foundations

The remaining steps instantiate the generic exact-carrier module twice
(`A → A_p` then `A_p → R`) on the canonical tower.  The mathematical building
blocks are verified to be in place:

- The scalar tower `IsScalarTower A (T.StageRing i) (T.StageRing (i+1))` (needed
  as the `[IsScalarTower A B₀ B₁]` input of the generic module) is derivable via
  `IsScalarTower.of_algebraMap_eq` and `T.stageBaseHom_comp_adjacentHom`.
- The generic action `SimultaneousBaseChange.simultaneousBaseChangeAction`
  instantiates with `A' := Localization.AtPrime (w.basePrime π)`,
  `B₀ := T.StageRing i`, `B₁ := T.StageRing (i+1)`,
  `Q := CanonicalAdjacentQuotient T i`, `ρ := canonicalGlobalAdjacentAction`.

The outstanding work is the dependent-type plumbing that aligns the generic
carriers `A_p ⊗[A] T.StageRing (i+1)` with the padded carriers
`CanonicalLocalizedStage T p (i+1) = A_p ⊗[A] T.StageRing (canonicalStageIndex T (i+1))`
(the `canonicalStageIndex_of_lt` / `canonicalStageIndex_succ_of_lt` boundary
transport), the second base change over `A_p → R`, the single map identity
`doubleSimultaneousBaseChangeMap_eq_canonicalRawCompletedStageMap` aligning the
algebra structures, and the unit-of-two discipline (`hTwoV → hTwoAp → hTwoR`).
These, together with Prompts 3–5 (the `RawCompletedTwoGroupStageSystem` /
`WittLiftToCoverData` assembly and the source-derived GST kernel), remain to be
built.

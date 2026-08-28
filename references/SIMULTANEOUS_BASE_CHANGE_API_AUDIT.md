# Simultaneous base-change API audit (Prompt 1)

Module: `RequestProject/Conditional/SimultaneousAdjacentBaseChange.lean`
Namespace: `VasiuICM.SimultaneousBaseChange`
Universes: `uA uA' uB₀ uB₁ uQ` (all independent; verified by an unequal-universe
regression `example`).

Generic data (no Shimura varieties / Witt lifts / completions / two-group towers):
```
{A A' B₀ B₁ Q : Type*}
[CommRing A] [CommRing A'] [CommRing B₀] [CommRing B₁]
[Algebra A A'] [Algebra A B₀] [Algebra A B₁]
[Algebra B₀ B₁] [IsScalarTower A B₀ B₁] [Group Q]
```
The compatibility `algebraMap A B₁ = (algebraMap B₀ B₁).comp (algebraMap A B₀)` is
carried by `[IsScalarTower A B₀ B₁]`. The exact carriers are
`C₀ := A' ⊗[A] B₀` and `C₁ := A' ⊗[A] B₁`.

## Delivered targets (all `sorry`-free)

| target | status |
|---|---|
| `simultaneousBaseChangeMap` | ✅ `C₀ →ₐ[A'] C₁`, `= TensorProduct.map (id A') (IsScalarTower.toAlgHom A B₀ B₁)` |
| `simultaneousBaseChangeMap_tmul` (+ `_includeLeft`, `_includeRight`) | ✅ |
| `simultaneousBaseChangeAlgebra` | ✅ the *only* `Algebra C₀ C₁`, `= map.toRingHom.toAlgebra` |
| `simultaneousBaseChange_isScalarTower` | ✅ `IsScalarTower A' C₀ C₁` |
| `simultaneousBaseChangeActionA'` (+ `_tmul`, `_fixes_map`) | ✅ `Q →* (C₁ ≃ₐ[A'] C₁)` |
| `simultaneousBaseChangeAction` | ✅ `Q →* (C₁ ≃ₐ[C₀] C₁)` |
| `simultaneousBaseChangeAction_tmul` | ✅ `q (a' ⊗ b₁) = a' ⊗ ρ q b₁` |
| `simultaneousBaseChangeAction_fixes_lower` | ✅ fixes `algebraMap C₀ C₁ x` |
| `isInvariant_simultaneousBaseChange_of_card_isUnit` | ✅ Reynolds average, direct (no associativity transport) |
| `isInvariant_simultaneousBaseChange_orderTwo` | ✅ from `card = 2`, `IsUnit (2 : A')` |
| `moduleFinite_simultaneousBaseChange` | ✅ `[Module.Finite A B₁] ⇒ Module.Finite C₀ C₁` |
| `injective_simultaneousBaseChange_of_flat` | ✅ `[Module.Flat A A']` + injective `algebraMap B₀ B₁` |

Design note: the map is defined argument-free using
`IsScalarTower.toAlgHom A B₀ B₁` rather than an explicit `f`. This is the option
the prompt permits and is exactly the map used in both intended instantiations
(`A → A_p` and `A_p → R`), where the extension is the scalar-tower map. It makes
`simultaneousBaseChangeAction_fixes_lower` hold automatically (every `ρ q` fixes
the image of `B₀`), so no compatibility hypothesis is threaded through the API.

## Exact Mathlib API used

- Map / action:
  - `Algebra.TensorProduct.map (f : A →ₐ[S] C) (g : B →ₐ[R] D) : A ⊗[R] B →ₐ[S] C ⊗[R] D`
  - `Algebra.TensorProduct.congr (e : A ≃ₐ[S] C) (g : B ≃ₐ[R] D) : A ⊗[R] B ≃ₐ[S] C ⊗[R] D`
  - `AlgEquiv.restrictScalars A : (B₁ ≃ₐ[B₀] B₁) → (B₁ ≃ₐ[A] B₁)` (needs `IsScalarTower A B₀ B₁`)
  - `IsScalarTower.toAlgHom A B₀ B₁ : B₀ →ₐ[A] B₁`, `IsScalarTower.coe_toAlgHom'`
  - `AlgEquiv.commutes` (each `ρ q` fixes the image of `B₀`)
- Invariants (Reynolds):
  - `Algebra.IsInvariant`, its `.isInvariant` field
  - `MulSemiringAction.compHom`, `Nat.cast_smul_eq_nsmul`, `IsUnit.val_inv_mul`,
    `Finset.sum_const`, `Equiv.sum_comp (Equiv.mulLeft g)`
- Module finiteness:
  - `Module.Finite.base_change A A' B₁ : Module.Finite A' (A' ⊗[A] B₁)`
  - `Module.Finite.of_restrictScalars_finite A' C₀ C₁` (uses `simultaneousBaseChange_isScalarTower`)
- Injectivity under flat base change:
  - **`Module.Flat.lTensor_preserves_injective_linearMap`** — this is the exact
    theorem requested; the pinned Mathlib (v4.28.0) has it. `simultaneousBaseChangeMap`
    coincides pointwise with `LinearMap.lTensor A' (IsScalarTower.toAlgHom A B₀ B₁).toLinearMap`.

## Mathlib-gap outcome

No gap. The narrow `FlatTensorInjectivityPackage` fallback described in Prompt 1
§7 was **not** needed, because `Module.Flat.lTensor_preserves_injective_linearMap`
is present in the pinned library. No `structure` primitive was introduced.

## Regression (§8)

- Unequal universes `Type 0..4`: map + action elaborate.
- Two successive base changes: `C₁ = A' ⊗[A] B₁` over `C₀ = A' ⊗[A] B₀` is fed as
  the `B₁` input of a second base change along `A' → A''`, giving
  `A'' ⊗[A'] C₁` over `A'' ⊗[A'] C₀`. This is the "instantiate twice" pattern and
  relies only on `simultaneousBaseChange_isScalarTower`.

## Axioms

`#print axioms` on `isInvariant_simultaneousBaseChange_orderTwo`,
`moduleFinite_simultaneousBaseChange`, `injective_simultaneousBaseChange_of_flat`,
and `simultaneousBaseChangeAction` reports only `propext`, `Classical.choice`,
`Quot.sound` (the action uses just `propext`, `Quot.sound`).

## Relative module-finiteness repair (later round)

**Mismatch found.** The theorem previously named `moduleFinite_simultaneousBaseChange`
was documented as the *relative* base-change statement (`Module.Finite B₀ B₁ →
Module.Finite C₀ C₁`) but its actual hypothesis was `[Module.Finite A B₁]`
(finiteness over the *original* base). Its type said `B₁/A` while the prose said
`B₁/B₀`.

**Repair.**
- The old theorem was renamed to
  `moduleFinite_simultaneousBaseChange_of_baseFinite`, and its docstring was
  corrected to state its true hypothesis `[Module.Finite A B₁]`.
- The name `moduleFinite_simultaneousBaseChange` now denotes the *genuine
  relative* theorem with hypothesis `[Module.Finite B₀ B₁]`. It is proved by the
  elementary finite-generator argument (Prompt 1, route B): if `S ⊆ B₁` is a
  finite `B₀`-spanning set then `{1 ⊗ s | s ∈ S}` spans `C₁` over `C₀`, via the
  `C₀`-action identities `(1 ⊗ c) • (a' ⊗ y) = a' ⊗ (c • y)` and
  `(a' ⊗ 1) • (1 ⊗ y) = a' ⊗ y`, with `Submodule.span_induction` on the
  `B₀`-span membership. It needs neither `Module.Finite A B₁` nor
  `IsNoetherianRing A` (no Noetherian/associativity machinery).
- API used: `Module.finite_def`, `Submodule.eq_top_iff'`, `Submodule.span_induction`,
  `Submodule.subset_span`, `Algebra.smul_def`, `Algebra.TensorProduct.map_tmul`,
  `Algebra.TensorProduct.tmul_mul_tmul`.
- A regression `example` (§3) is included whose only finiteness hypothesis is
  `[Module.Finite B₀ B₁]` (no `Module.Finite A B₁`, no `IsNoetherianRing A`);
  the genuine theorem elaborates there.
- `#print axioms moduleFinite_simultaneousBaseChange` = `propext, Classical.choice,
  Quot.sound`.

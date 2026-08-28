# Architecture inversion — cluster 1: perfect alternating forms

One semantic notion, and only one, has been moved from

```text
caller-selected predicate in the blueprint signature
```

to

```text
source-faithful global mathematical definition.
```

The chosen cluster is **perfect alternating forms**, selected because the
source-fidelity audit (`SEMANTIC_DEFINITION_SOURCE_FIDELITY.md`, notion 1)
classifies it `EXACT_MATCH`: Vasiu states the definition in elementary
module-theoretic terms, and Mathlib has everything needed to transcribe it.

No other semantic notion was touched.  In particular `IsGoodLatticeAt` and
`IsIsogeny` were **not** migrated: the audit shows the available proxies are not
Vasiu's notions (`p`-saturation is not Vasiu's good-lattice condition, and
Vasiu's isogenies are morphisms of group schemes, not of abstract groups).

---

## 1. Source definition

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*,
arXiv `math/0307098v1`, **§2.1 (Notations and conventions)**:

> For every free module `M` of finite rank over a commutative ring `R` we denote
> by `M*` its dual. […] A bilinear form on `M` is called **perfect** if it
> induces an isomorphism from `M` into its dual `M*`. […] A pair `(M,ψ)` with
> `M` as above and with `ψ` a perfect alternating form on it, is called a
> **symplectic space** over `R`.

The same condition is spelled out again in §1.2.6.1 ("the induced
`ℤ_(p)`-linear map from `L` into its dual `L*` is an isomorphism") and is the
first half of the good-lattice condition of §5.8.3.

---

## 2. Concrete Lean definition

New file `RequestProject/Concrete/PerfectAlternating.lean` (imports Mathlib
only, via `RequestProject/Concrete/AlternatingPairing.lean`):

```lean
def IsPerfectAlternating [CommRing R] [AddCommGroup M] [Module R M]
    (b : LinearMap.BilinForm R M) : Prop :=
  (∀ x, b x x = 0) ∧ Function.Bijective (alternatingPairingMap b)
```

where `alternatingPairingMap b : M →ₗ[R] Module.Dual R M` is `x ↦ b x`, the
"induced map into the dual" of the source.  For a linear map of `R`-modules,
bijectivity is exactly being an isomorphism, so this is the source condition.
The source additionally assumes `M` free of finite rank; the Lean definition
does not, so it agrees with the source wherever the source applies and is
stated for general modules.

Proved in the same file:

| kind | theorem | content |
| --- | --- | --- |
| projections | `IsPerfectAlternating.isAlt`, `.perfect`, `.neg_swap` | alternation, unimodularity, antisymmetry |
| **positive example** | `standardSymplectic_isPerfectAlternating` | the standard rank-two form `x₀y₁ − x₁y₀` on `ℤ²` is a perfect alternating form, i.e. `(ℤ², ψ)` is a symplectic space over `ℤ` in the sense of §2.1 |
| **negative example** | `doubledSymplectic_not_isPerfectAlternating` | its double is alternating but **not** perfect over `ℤ`: every value of its pairing map is even, so the first coordinate functional is not in the image |
| **stability theorem needed by the blueprint** | `IsPerfectAlternating.directSum` | a direct sum of perfect alternating forms is a perfect alternating form (the Segre step of Vasiu §6.5.1) |

Dependency direction, as required:

```text
Mathlib
  → RequestProject.Concrete.AlternatingPairing
  → RequestProject.Concrete.PerfectAlternating
      → RequestProject.Conditional.HodgeCoverTheory        (adapter)
          → RequestProject.Conditional.GoodHodgeCover*      (blueprint)
```

Nothing in `RequestProject/Concrete/` imports a blueprint module.

---

## 3. Files changed

| file | change |
| --- | --- |
| `RequestProject/Concrete/AlternatingPairing.lean` | generalized `alternatingPairingMap` from `ℤ` to an arbitrary commutative ring; added the `simp` lemma `alternatingPairingMap_apply` |
| `RequestProject/Concrete/PerfectAlternating.lean` | **new** — the definition, its projections, the positive and negative examples, `directSumAlternatingForm`, and the direct-sum stability theorem |
| `RequestProject/Concrete/ToyGroupLatticeSemantics.lean` | removed `ToyIsPerfectAlternating`; the notion is no longer a toy proxy |
| `RequestProject/Conditional/HodgeCoverTheory.lean` | removed the field `HodgeCoverTheory.IsPerfectAlternating`; replaced the three `GoodHodgeCoverData` fields `alternatingForm_isAlt`, `alternatingForm_perfect`, `perfectAlternating_semantic` by the single field `alternatingForm_perfectAlternating : IsPerfectAlternating alternatingForm`; added the two projections as theorems |
| `RequestProject/Conditional/GoodHodgeCoverData.lean` | removed the local `directSumAlternatingForm` and `directSumPerfectAlternating` (now global); removed the assumed interface field `ProductReflexAndIsogenyTheorem.perfectAlternating_prod`; the §6.5.1 product now *proves* perfect alternation of the product form via `IsPerfectAlternating.directSum` |
| `RequestProject/Conditional/GoodHodgeCoverClassicalCases.lean` | `ClassicalRepresentationTheorems`: the three fields `alternating`, `perfect`, `perfect_semantic` replaced by the single `perfectAlternating : IsPerfectAlternating U.alternatingForm` |
| `RequestProject/Audit/TrivialMoonenModel.lean` | trivial theory no longer interprets `IsPerfectAlternating`; `trivialModel_cover_semantics_trivial` lost its perfect-alternating conjunct, replaced by the genuine `trivialModel_cover_perfectAlternating` |
| `RequestProject/Audit/NontrivialToyModel.lean` | removed the duplicated rank-two symplectic material; `toy_perfectAlternating_separates` now states the witnesses against the global definition |
| `RequestProject/Audit/GateTests.lean` | added the cluster-1 regression fixture and the environment guard (§5 below) |

---

## 4. Old signature fields removed

| removed field | where it lived | replacement |
| --- | --- | --- |
| `HodgeCoverTheory.IsPerfectAlternating` | the ambient theory | the global `VasiuICM.IsPerfectAlternating` |
| `GoodHodgeCoverData.perfectAlternating_semantic` | the cover record | none — subsumed by `alternatingForm_perfectAlternating` |
| `GoodHodgeCoverData.alternatingForm_isAlt` (field) | the cover record | now a **theorem** of the same name |
| `GoodHodgeCoverData.alternatingForm_perfect` (field) | the cover record | now a **theorem** of the same name |
| `ProductReflexAndIsogenyTheorem.perfectAlternating_prod` | the §6.5.1 product interface | **proved** by `IsPerfectAlternating.directSum` |
| `ClassicalRepresentationTheorems.alternating` / `.perfect` / `.perfect_semantic` | the §§6.5–6.6 representation interface | the single field `perfectAlternating` |

The substantive change is the last two rows together with the first: a caller
can no longer (i) choose what "perfect alternating" means, (ii) assert that its
own form has that property under its own meaning, nor (iii) *assume* that the
product of two such forms again has it.

---

## 5. Gate regression test

`RequestProject/Audit/GateTests.lean` now contains two checks that a future
reintroduction of a caller-selected `IsPerfectAlternating` is flagged:

1. the fixture

   ```lean
   structure ReintroducedPerfectAlternatingField where
     Carrier : Type
     IsPerfectAlternating : Carrier → Prop
   ```

   with the expectation `("G3", ``ReintroducedPerfectAlternatingField, .error, true)`
   in the harness — so if Gate G3 ever stops flagging such a field, the
   regression suite fails;

2. an environment guard that fails elaboration (hence `lake build`, hence CI) if
   the projection `VasiuICM.HodgeCoverTheory.IsPerfectAlternating` reappears:

   ```text
   info: cluster-1 guard: `IsPerfectAlternating` is not a caller-selected field
   ```

The regression suite now reports **22 expectations met** (previously 21).

---

## 6. Gate violations

| quantity | before | after |
| --- | --- | --- |
| error-severity violations | 0 | 0 |
| warnings | 0 | 0 |
| informational findings (total) | 105 | 104 |
| G3 informational findings | 57 | 56 |

Gate violations removed: the G3 finding

```text
[semantic-predicate] field `IsPerfectAlternating` defines a named semantic
predicate as a structure parameter
```

against `VasiuICM.HodgeCoverTheory`.

New gate violations introduced: **none**.

---

## 7. Exact remaining semantic fields of `VasiuICM.HodgeCoverTheory`

As reported by Gate G3 after the inversion:

| field | fidelity status |
| --- | --- |
| `IsHodgeDatum` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsIsogeny` | `SOURCE_NOT_YET_FORMALIZED` (toy proxy exists) |
| `IsIntegralModel` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsUnramified` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsLevelCompatible` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsGoodLatticeAt` | `SOURCE_NOT_YET_FORMALIZED` (toy proxy is **not** the source notion) |
| `IsGoodEmbeddingAt` | `SOURCE_NOT_YET_FORMALIZED` |
| `IsCentralExtension` | `SOURCE_TEXT_UNAVAILABLE` / `SOURCE_NOT_YET_FORMALIZED` |

Non-predicate abstractions that also remain caller-selected: `ShimuraDatum`,
`AdjointGroup`, `AdjointDatum`, `DerivedGroup`, `DatumProduct`,
`ReflexFieldObject`, `ReflexField`, `ReflexComposite`, `ToricReflexField`,
`IntegralModel`, `HyperspecialLevel`, and the three goodness-stability fields
`goodLattice_prod`, `goodEmbedding_comp_equiv`, `goodEmbedding_prod`.

---

## 8. Verification

```text
$ lake build
Build completed successfully (8302 jobs).

$ ./scripts/run_semantic_gates.sh
  gates: PASS
info: semantic gate regression suite: 22 expectations met
info: cluster-1 guard: `IsPerfectAlternating` is not a caller-selected field
info: semantic gates: 0 violations, 104 findings recorded in AUDIT/gate_report.md
exit status 0
```

No `sorry`, `admit`, `axiom`, `unsafe` declaration or `implemented_by`
attribute occurs anywhere in `RequestProject`.

---

## 9. Status

Unchanged by this round:

```text
The Moonen layer remains a compiled blueprint.
The trivial model demonstrates semantic trivializability of the abstract layer.
The toy model demonstrates only that the framework can express nontrivial
predicates.
No intended Shimura-theoretic semantic instance has been constructed.
```

The only addition is that one semantic notion — perfect alternating forms — is
now a source-faithful global mathematical definition rather than a
caller-selected predicate.

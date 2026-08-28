# Preabelian-transfer architecture inversion (Job C)

Date: 2026-08-15.
Cluster: `VasiuICM.CorrectedPreabelianSourceData` / preabelian transfer
(GST §8.2.4 with Corollary 8.2.3; Vasiu §6.2.3, [Va3, Lem. 6.2.3]).
Files touched in this session:

* `RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`
  (compilation repair + anti-vacuity repair + restrictiveness theorems)
* `RequestProject/Audit/GateTests.lean` (new focused inversion guard)
* `RequestProject/Audit/SourceTypeCensus.lean` (classification registered)
* this report (new)

Nothing else was modified. `PreabelianCorrectedPassage.lean` (user-provided
content) is left in place and is now marked *superseded for source-facing
purposes* in the census. The regenerated `AUDIT/` artifacts of an interrupted
whole-project build were restored to their committed state: no audit marathon
was run in this session, so no audit artifact is republished from a partial
elaboration.

## 1. Compilation repair

The module as it stood did not elaborate. The root cause was a single
precedence error in the finite-level tower:

```lean
transition : ∀ {i j : Level}, i ≤ j → (quotient j).carrier ⟶ (quotient i).carrier
```

`⟶` (precedence 10) binds *looser* than `→`, so this parsed as
`((i ≤ j → (quotient j).carrier) ⟶ (quotient i).carrier)`; the field
`transition_etale` then failed, the structure `FiniteLevelTower` was never
added to the environment, and eight further errors cascaded (`levelPreorder`
attribute, `transition_comp_etale`, `const`, the `baseTower` field of the
carrier, `tower_transition_proEtale`, and both anti-vacuity definitions). The
fix is the explicit grouping

```lean
transition : ∀ {i j : Level}, i ≤ j → ((quotient j).carrier ⟶ (quotient i).carrier)
```

after which the module elaborates with no error and no `sorry`.

## 2. The anti-vacuity defect and its repair

The interpreted boundary was

```lean
IsProEtaleCover := fun _ => True
IsNormalizationOfIn := fun _ _ _ _ => True
IsIntegralCanonicalModel := fun _ _ _ _ _ _ => True
icm_smooth := by rintro G H X E w M -; exact IntegralModelScheme.affine_smooth _
```

This is unsound as a model, in two distinct senses.

1. **It does not typecheck.** With `IsIntegralCanonicalModel := True`, the
   honest constraint `icm_smooth` demands `Smooth M.structureMorphism` for an
   *arbitrary* model `M` over an arbitrary `Spec O_(w)`, and
   `IntegralModelScheme.affine_smooth` only proves it for the affine model, so
   the required implication is not provable — as the compiler reported.
2. **Even if it had typechecked it would be vacuous.** Setting all three
   external predicates to `True` makes every clause of the endpoint
   (pro-étaleness, normalization, the integral-canonical-model property) hold
   of every object, so the "model" would witness nothing.

The repair interprets each of the three external predicates by a *restrictive*
condition on actual objects:

| external predicate | toy interpretation | why it is honest |
| --- | --- | --- |
| `IsProEtaleCover f` | `AlgebraicGeometry.Etale f ∧ AlgebraicGeometry.Surjective f` | the strongest actual approximation available in pinned Mathlib; makes the boundary's constraint `proEtale_of_etale_surjective` a tautology of the interpretation rather than a fiat |
| `IsNormalizationOfIn f G H X` | `CategoryTheory.IsIso f` | in the toy situation the model *is* its own normalization, so the normalization morphism is an actual isomorphism |
| `IsIntegralCanonicalModel G H X E w M` | `M = IntegralModelScheme.affine w.localRing` | an actual equality of actual models; this is exactly what makes `icm_smooth` provable (`rintro … rfl; exact affine_smooth _`), so smoothness is *deduced* from the identification of `M` |

With these meanings the model must now discharge, for its own data, actual
`Etale`, actual `Surjective`, actual `IsIso` and an actual identification of
the model — all by construction on actual affine schemes, none by fiat.

### The interpretations are proved to be restrictive

Three theorems in `RepresentedPreabelianTransferModel` exhibit actual objects
that the interpretation actually rejects, so none of the three predicates can
be `True` in disguise:

```lean
theorem geometryBoundary_isProEtaleCover_not_trivial :
    ¬ ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), geometryBoundary.IsProEtaleCover f

theorem geometryBoundary_isNormalizationOfIn_not_trivial :
    ¬ ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (G' : AffineGroupHopf.{0, 0} ℚ)
      (H : Subgroup (G'.Points ℚ)) (X' : shimuraBoundary.Datum),
        geometryBoundary.IsNormalizationOfIn f G' H X'

theorem geometryBoundary_isIntegralCanonicalModel_not_trivial :
    ¬ ∀ M : IntegralModelScheme prime.localRing,
        geometryBoundary.IsIntegralCanonicalModel G ⊥ PUnit.unit
          ReflexNumberField.rat prime M
```

The witness is the actual morphism `Spec 0 ⟶ Spec ℚ` of actual schemes (whose
source has no points, so it is actually not surjective and actually not an
isomorphism) and the actual model over `Spec O_(v)` whose carrier is the actual
empty scheme `Spec 0` (which is actually not the affine base model, since
`Spec O_(v)` has at least one point).

## 3. Clause-by-clause status of the carrier

| source clause (GST §8.2.4 / Cor. 8.2.3) | old field (`CorrectedPreabelianSourceData`) | actual carrier now used |
| --- | --- | --- |
| `E(G₁,X₁) = E(G,X)` | `SourceReflexFieldIdentification : Prop` + witness | actual equality of actual `ReflexNumberField`s |
| `E(G₂,X₂) ⊇ E(G,X)` | `TargetReflexFieldIdentification : Prop` + witness | actual `≤` of actual subfields of one `AlgebraicClosure ℚ` |
| `E(G₂,X₂) ⊇ E(G₁,X₁)` | not present | **proved** (`coverReflexField_le_target`) |
| the primes `v`, `v₂`, `v₂ ∣ v` | absent | actual prime ideals of actual `𝓞 E`, actual contraction along the actual induced map (`ReflexPrimeDatum`, `LiesOver`) |
| `O_(v)`, `O_(v₂)` and the map between them | absent | actual `Localization.AtPrime`s, actual `Localization.localRingHom` |
| the models `M`, `M₁` | `LowerIntegralModel : Type u`, `SourceNormalization : Type u` | actual `AlgebraicGeometry.Scheme`s with actual morphisms to actual `Spec O_(v)` (`IntegralModelScheme`) |
| `M_{O_(v₂)}` | absent | actual pullback of schemes (`baseChange`) |
| "open closed subscheme" | `IsOpenClosedTargetMap` (caller predicate) | Mathlib's actual `IsOpenImmersion` + `IsClosedImmersion` |
| smoothness of the models | `IsSourceSmooth`, `IsTargetSmooth` (caller predicates) | Mathlib's actual `AlgebraicGeometry.Smooth`, **derived** from the ICM property via `icm_smooth` |
| finite-level tower `M/H^(p)` and its étale transitions | `FiniteLevel : LevelIndex → Type u`, `IsFiniteEtaleTransition`, `IsCompatibleFamily` | `FiniteLevelTower`: actual schemes, actual `AlgebraicGeometry.Etale` transitions, actual equalities of actual morphisms; composites proved étale |
| "normalization" as an operation | `TargetNormalization : Type u` | Mathlib's actual `integralClosure` with proved integrality and idempotence (`ringNormalization`) |
| hyperspecial levels, `H_{2p} ↦ H_p` | `SourceHyperspecialIdentification`, `TargetHyperspecialIdentification` (bare `Prop`s) | actual subgroups of actual point groups (Job B's `IntegralModelAtP`), actual containment, with `pointsMap_mem_base_level` proved |
| `G₂^der → G^der` is an isogeny | detached predicate | actual `AffineGroupHopf.Hom` between actual closed subgroups with Job A's shared `RepresentedGroupBoundary.IsCentralIsogeny` |
| `G₁^der = G₂^der` | absent | actual morphism plus actual isomorphism property, with the induced `≃*` on actual point groups |
| pro-étaleness, scheme normalization, ICM property | four bare `Prop`s + six caller predicates on caller types | the **three** predicates of `ModelGeometryBoundary`, each indexed by actual schemes, morphisms, groups, levels, data and reflex primes, with two honest implications |
| [Va3, Lem. 6.2.3] / [Va6, Prop. 2.4.3] | conclusion supplied as data | isolated as the single hypothesis `Va3Lemma623TransferTheorem`, which *produces* the target model |

## 4. Registration

`RequestProject/Audit/SourceTypeCensus.lean` now records

```
@[moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT "…"]
  VasiuICM.CorrectedPreabelianTransferData
```

with the field-level justification quoted above, and marks
`VasiuICM.CorrectedPreabelianSourceData` (still `BARE_PROP_PLACEHOLDER`) as
superseded for source-facing purposes.

It is **not** TYPE_EXACT: pro-étaleness, the scheme-theoretic normalization
property and the integral-canonical-model property are external (pinned Mathlib
has no pro-étale site and no integral canonical models), as is the transfer
theorem itself, together with the inherited Shimura-datum,
represented-group and good-embedding boundaries.

## 5. The focused gate guard

`RequestProject/Audit/GateTests.lean` gains one elaboration-time guard
(`preabelian-transfer architecture-inversion guard`) which fails the build if:

* any of the fifteen replaced field names (`SourceNormalization`,
  `TargetNormalization`, `LowerIntegralModel`, `FiniteLevel`, the four
  `…Identification`s, `IsProEtale…`, `Is…Smooth`, `IsOpenClosedTargetMap`,
  `Is…IntegralCanonicalModel`) reappears as a field of the corrected carrier;
* any of fourteen actual-carrier fields stops mentioning its actual type
  (`AffineGroupHopf`, `AffineGroupHopf.Hom`, `ClosedSubgroup`,
  `IsCentralIsogeny`, `IntegralModelAtP`, `Subgroup`, `ReflexPrimeDatum`,
  `ReflexPrimeDatum.LiesOver`, `IntegralModelScheme`, `FiniteLevelTower`,
  `CorrectedGoodHodgeCoverSourceData`);
* the finite-level tower stops requiring Mathlib's actual
  `AlgebraicGeometry.Etale` transitions;
* **the interpreted boundary mentions `True`**, or stops using
  `AlgebraicGeometry.Etale`, `AlgebraicGeometry.Surjective`,
  `CategoryTheory.IsIso` and `IntegralModelScheme.affine` — this is the
  anti-vacuity half of the guard;
* any of the three restrictiveness theorems, the inhabitant `data`,
  `endpoint_holds`, `actual_content`, `gst_8_2_4_preabelian_transfer` or
  `Va3Lemma623TransferTheorem` disappears.

## 6. Build status and scans

Focused builds only (no whole-project audit run):

* `lake build RequestProject.Conditional.CorrectedPreabelianTransferSourceData`
  — success;
* `lake build RequestProject.Audit.GateTests RequestProject.Audit.SourceTypeCensus`
  — success, with the new guard logging its pass message.

Forbidden-pattern scan over the three touched Lean files: no `sorry`, no
`admit`, no `axiom`, no `unsafe`, no `@[implemented_by]`, no `native_decide`.

Axiom check (printed by the module itself): `gst_8_2_4_preabelian_transfer`,
`CorrectedPreabelianTransferData.actual_content`, `endpoint_holds` and the three
restrictiveness theorems all depend only on
`[propext, Classical.choice, Quot.sound]`.

## 7. Remaining external boundary for this cluster

1. **Pro-étale morphisms of schemes** — no pro-étale site in pinned Mathlib;
   only the étale + surjective approximation is available.
2. **Scheme-theoretic normalization of a model in a Shimura variety at finite
   level** — the affine/ring-level operation is Mathlib's `integralClosure`
   (constructed here), but the global scheme statement is external.
3. **The integral-canonical-model property** (Vasiu Def. 3.2.3) — external, but
   constrained to imply actual `AlgebraicGeometry.Smooth`ness.
4. **[Va3, Lem. 6.2.3] / [Va6, Prop. 2.4.3]** — the transfer theorem itself,
   isolated as one named hypothesis producing the target model.
5. The inherited boundaries of Jobs A and B: `ShimuraDatumBoundary`,
   `RepresentedGroupBoundary` over `ℚ` and `ℤ_(p)`, `GoodEmbeddingBoundary`.

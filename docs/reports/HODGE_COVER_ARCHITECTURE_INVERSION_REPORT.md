> **Historical architecture report, superseded by Revision 5.5.** The
> `AbelianTypeRealization` and universal `derivedIsogeny` design described
> below was invalid because the selected closed subgroup was not constrained
> to be the actual derived subgroup; both have been removed from the modular
> path. `IntegralModelAtP` now carries flatness and a generic-fibre isomorphism
> only. It does not certify unramifiedness or hyperspeciality. The live carrier
> and exact frontier are recorded in `CorrectedHodgeCoverSourceData.lean` and
> `CURRENT_FRONTIER.md`; the tables and theorem signature below are retained
> only as historical evidence.

# Good-Hodge-cover architecture inversion (Job B)

Date: 2026-08-15.
Cluster: `VasiuICM.HodgeCoverTheory` / good Hodge cover (Vasiu §6.5.1,
Theorem 6.5.1.1).
Files touched:

* `RequestProject/Conditional/CorrectedHodgeCoverSourceData.lean` (new)
* `RequestProject/Concrete/AffineGroupMorphismProperties.lean`
  (shared represented-group boundary, added at the start of Job B and also
  consumed by the Job A cluster)
* `RequestProject/Conditional/DerivedCentreReductivity.lean`
  (now extends the shared boundary instead of duplicating it)
* `RequestProject/Audit/GateTests.lean` (new architecture-inversion guard)
* `RequestProject/Audit/SourceTypeCensus.lean` (classification updated)

Nothing in the AE.3/GL cone was modified. `HodgeCoverTheory.lean` itself was
left in place (user-provided content is not deleted); it is now marked
*superseded for source-facing purposes* in the census, and the corrected
carrier lives in the new module.

## 1. The source clauses, read from the primary text

Vasiu, §6.4.2 and §6.5.1 with Theorem 6.5.1.1:

* §6.4.2: the prime satisfies `p ≥ 5`; the input is an adjoint Shimura pair
  `(G, X)` of adjoint abelian type with `G` unramified over `ℚ_p`.
* §6.5.1: `G = Res_{F/ℚ} G^s` with `F` a totally real number field unramified
  at `p` and `G^s` absolutely simple adjoint over `F`.
* Theorem 6.5.1.1: there is a *good Hodge cover* `(G₁, X₁)` such that
  a) `(G₁,X₁)` is of Hodge type with `X₁^{ad} = X` and `G = G₁/Z(G₁)`;
  b) for every abelian-type realization `(G̃₁, X̃₁)` of the same adjoint datum
     there is an isogeny `G₁^{der} → G̃₁^{der}`;
  c) `E(G₁,X₁) = E(G,X) · E(Res_{K/ℚ} 𝔾_m, h_T)`;
  d) the symplectic embedding is good with respect to `p` — the §5.8.3 lattice
     condition (perfect induced form + reductive Zariski closure) together with
     the §5.8.1 goodness condition — and there is a hyperspecial level at `p`
     compatible with that of `(G,X)`.

Of these, c) is the only clause whose *field-theoretic* content the repository
can already prove (compositum of actual subfields of one algebraic closure);
the perfectness half of d) is proved; a) and b) are typed statements about
actual represented groups whose *existence* proof is external; the Weil
restriction of §6.5.1 has no pinned-Mathlib construction.

### Dependency diagram (as implemented)

```
ReflexNumberField ──────────────┐
  composite / ≤                 │
TotallyRealUnramifiedField p ───┤
  (NumberField, IsTotallyReal)  │
AffineGroupHopf ℚ  ─────────────┤        CorrectedGoodHodgeCoverSourceData
  Hom, ClosedSubgroup, kernel   ├──────►   p hp S Φ Ψ L
  IsCentral, Points             │        (partitioned carrier)
GoodLatticeSourceContext p hp   │             │
  (symplectic space, lattice,   │             ▼
   perfect alternating form)    │        vasiu_theorem_6_5_1_1
IntegralModelAtP p hp Ψ G ──────┤        actual_content
  (ℤ_(p)-group + baseChange ≅)  │
IsWeilRestrictionOf F G^s G ────┘
                                 external: ShimuraDatumBoundary,
                                           RepresentedGroupBoundary (Φ, Ψ),
                                           GoodEmbeddingBoundary
```

## 2. Clause-by-clause inversion table

| source clause | old semantic field (`HodgeCoverTheory`) | actual carrier now used | status |
| --- | --- | --- | --- |
| the groups `G`, `G₁`, `G^s`, realizations | `Group : Type u` + `[Group …]`, `CoverGroup : Type u`, `realizationGroup : AbelianRealization → Type u` | `adjointGroup`, `coverGroup : AffineGroupHopf.{0,v} ℚ`, `simpleAdjointGroupOverF : AffineGroupHopf F`, `AbelianTypeRealization.group` | **actual represented groups** |
| adjoint group of a group | `AdjointGroup : (G : Type u) → [Group G] → Type u` + `adjointGroupIso` | `adjointGroup` supplied as an actual represented group, tied to the cover by the actual morphism `coverToAdjoint` and the actual kernel condition | actual |
| `G = G₁/Z(G₁)` | `AdjointGroup CoverGroup ≃* A.Group` (a quotient *named*, never constructed) | `coverCentre : coverGroup.ClosedSubgroup`, `coverCentre_isCentral : coverCentre.IsCentral`, and `Φ.IsCentralQuotient coverCentre coverToAdjoint` = actual `kernel coverToAdjoint = coverCentre` + actual schematic dominance + external fppf surjectivity | actual conditions, no faked quotient |
| derived group `G₁^{der}` | `DerivedGroup : Type u → Type u` + instance field | `coverDerived : coverGroup.ClosedSubgroup` | actual |
| isogeny of b) | `IsIsogeny : (G →* H) → Prop` (detached) | `derivedIsogeny : ∀ R, {φ : AffineGroupHopf.Hom … // Φ.IsCentralIsogeny φ}` — the shared Job A carrier: actual finite flat central kernel + the one external fppf half | actual morphism, Job A semantics reused (Objective B5) |
| central extension | `IsCentralExtension : (G →* H) → Prop`, `CentralExtensionTarget : Type u` | removed; subsumed by the shared `RepresentedGroupBoundary.IsCentralIsogeny` / `IsCentralQuotient` | eliminated |
| `F` totally real, unramified at `p` | *absent* (Weil restriction never appeared) | `totallyRealField : TotallyRealUnramifiedField p` — an actual `NumberField` with Mathlib's `IsTotallyReal` and the actual unramifiedness datum | actual |
| `G = Res_{F/ℚ} G^s` | *absent* | one boundary `IsWeilRestrictionOf F G^s G` whose content is the actual adjunction `G(B) ≃* G^s(F ⊗_ℚ B)` on actual point groups, indexed by the actual finite algebra extension and the two actual represented groups | **single** external construction boundary (Objective B4) |
| Shimura data, Hodge/abelian type, Deligne axioms | six independent fields (`ShimuraDatum`, `IsHodgeDatum`, `AdjointDatum`, `DatumProduct`, …) | one quarantined `ShimuraDatumBoundary`; even there the *group* argument of each predicate is an actual `AffineGroupHopf ℚ` and the reflex-field values are actual `ReflexNumberField`s | **single** external boundary (Objective B1) |
| reflex field `E(G,X)` | already `ReflexField : ShimuraDatum → ReflexNumberField` (kept) | `S.reflexField`, `S.toricReflexField : Datum → ReflexNumberField`; the caller cannot choose the codomain | actual (Objective B2) |
| c) compositum identity | `reflexFieldCompatibility` on the same actual fields | kept as an actual equality of actual subfields of `AlgebraicClosure ℚ`, and the two containments of the theorem are now **proved** from it | proved |
| good lattice at `p` | `IsGoodLatticeWithRespectTo` on a caller predicate | `goodLatticeContext : GoodLatticeSourceContext p hp (coverGroup.Points ℚ)` — actual symplectic space, actual alternating form, actual `ℤ_(p)`-lattice, actual injective map — indexed by the **actual group of rational points** of the actual represented cover group; perfectness is the actual global definition and is **proved** to follow | actual (Objective B3) |
| reductive Zariski closure / §5.8.1 goodness | fields of the giant caller structure | `GoodEmbeddingBoundary` — two predicates, both about the actual lattice/embedding data | external, narrowly typed |
| integral model at `p` | `IntegralModel : Type u → ℕ → Type u` + `IsIntegralModel`, `IsUnramified` | `IntegralModelAtP p hp Ψ G`: an actual `AffineGroupHopf (ℤ_(p))`, external reductivity via `Ψ`, and an actual `AffineGroupHopf.Hom (model.baseChange ℚ) G` proved to be an actual isomorphism | actual carrier, one external word |
| hyperspecial level | `HyperspecialLevel : Type u → ℕ → Type u` (a caller type) | `IntegralModelAtP.hyperspecialLevel : Subgroup (G.Points ℚ)`, the actual image of the actual integral points, with `mem_hyperspecialLevel_iff` proved | actual |
| level compatibility | `IsLevelCompatible : … → Prop` | `levelCompatibility`: an actual containment `level(G₁).map (pointsMap coverToAdjoint) ≤ level(G)` of actual subgroups | actual |
| `p ≥ 5` | `five_le_p` | unchanged, actual | actual |

## 3. What is now proved rather than assumed

Inside `CorrectedGoodHodgeCoverSourceData`:

* `kernel_coverToAdjoint`, `coverToAdjoint_dominant` — the actual kernel and
  dominance content of a) extracted from the central-quotient presentation.
* `reflexField_eq_sup`, `reflexField_base_le`, `toricReflexField_le`,
  `reflexField_finiteDimensional` — clause c) as actual field theory.
* `inducesPerfectFormOnLattice`, `psi_isAlt`, `lattice_form_perfect` — the
  perfectness half of §5.8.3 on the actual lattice.
* `symplecticEmbedding_injective` — the actual injectivity of the actual
  symplectic embedding.
* `pointsMap_mem_adjoint_level` — level compatibility pointwise on actual
  points.
* `weilRestrictionRationalPointsEquiv` — the Weil-restriction adjunction
  specialized to actual rational points.
* `derivedIsogeny_kernel_isCentral` — the kernel of each isogeny of b) is an
  actual central closed subgroup.
* `IntegralModelAtP.mem_hyperspecialLevel_iff`, `rationalPointsEquiv`.

## 4. The constructed theorem

```lean
theorem vasiu_theorem_6_5_1_1 (C : CorrectedGoodHodgeCoverSourceData p hp S Φ Ψ L) :
    (S.adjointDatum C.coverDatum = C.adjointDatum ∧
      AffineGroupHopf.Hom.kernel C.coverToAdjoint = C.coverCentre) ∧
    (∀ R : AbelianTypeRealization S C.adjointDatum,
      ∃ φ : AffineGroupHopf.Hom C.coverDerived.toAffineGroup R.derived.toAffineGroup,
        Φ.IsCentralIsogeny φ) ∧
    ((S.reflexField C.adjointDatum).field ≤ (S.reflexField C.coverDatum).field ∧
      (S.toricReflexField C.coverDatum).field ≤ (S.reflexField C.coverDatum).field) ∧
    (C.goodLatticeContext.InducesPerfectFormOnLattice ∧
      L.IsGoodEmbeddingWithRespectTo C.goodLatticeContext.embedding)
```

Classification: **TYPE_FAITHFUL_BLUEPRINT**. It is not promoted to TYPE_EXACT:
the existence of the good Hodge cover, the Shimura-theoretic vocabulary,
reductivity, fppf surjectivity, integral Zariski reductivity, §5.8.1 goodness
and the Weil restriction remain external.

## 5. Killing the trivial model (Objective B7)

* The `PUnit`/`True` interpretation can no longer instantiate the carrier: the
  fields it selected (`ShimuraDatum`, `AdjointGroup`, `DerivedGroup`,
  `IsIsogeny`, `IntegralModel`, `HyperspecialLevel`, `IsLevelCompatible`,
  `IsCentralExtension`, `IsUnramified`) no longer exist on the new structure.
  `#guard_msgs` fixtures in `CorrectedHodgeCoverSourceData.lean` record that
  `CorrectedGoodHodgeCoverSourceData.CoverGroup`, `.IntegralModel`,
  `.HyperspecialLevel`, `.IsIsogeny`, `.IsCentralExtension` and `.IsUnramified`
  are unknown constants.
* `actual_content` is the structural regression theorem: *every* inhabitant
  yields a finite-type Hopf algebra over `ℚ`, a number field of positive
  degree, a finite-dimensional reflex field and an actual perfect alternating
  `ℤ_(p)`-form on an actual lattice — none obtainable by choosing propositions.
* `RepresentedHodgeCoverModel` inhabits the carrier through actual Hopf
  objects (`p = 5`, `ℤ_(5)`, the trivial affine `ℚ`-group, the constructed
  comparison morphism proved to be an actual isomorphism, the zero symplectic
  space with its proved perfect alternating form), and `endpoint_holds` runs
  the endpoint on it. Anti-vacuity: the model must *construct* these objects,
  not select predicates.
* `RequestProject/Audit/GateTests.lean` carries a new elaboration-time
  architecture-inversion guard checking both halves: forbidden field names
  absent, actual-carrier field types mentioning `AffineGroupHopf`,
  `AffineGroupHopf.Hom`, `ClosedSubgroup`, `TotallyRealUnramifiedField`,
  `IsWeilRestrictionOf`, `GoodLatticeSourceContext`, `IntegralModelAtP`,
  `Subgroup`, `ReflexNumberField`.

## 6. Remaining external boundary (Target M work for this cluster)

1. **Shimura data.** `ShimuraDatumBoundary`: the datum `X`, Deligne's axioms,
   Hodge/abelian/adjoint-abelian type, and the construction of `E(G,X)` from an
   actual pair. This repository has no Shimura-datum carrier.
2. **Weil restriction.** `IsWeilRestrictionOf`: the construction of
   `Res_{A/k} H` as a represented affine group, i.e. a coordinate Hopf algebra
   over `k` corepresenting `B ↦ H(A ⊗_k B)`. Absent from pinned Mathlib.
3. **Reductivity and fppf surjectivity** of actual represented groups and
   morphisms (`RepresentedGroupBoundary`, shared with Job A) — over `ℚ` and
   over `ℤ_(p)`.
4. **Existence of the central quotient** `G₁/Z(G₁)` as a represented group
   (the missing half of `IsCentralQuotientPresentation`), and the existence of
   the good Hodge cover itself.
5. **§5.8.3 reductive Zariski closure** and **§5.8.1 goodness** of the
   symplectic embedding (`GoodEmbeddingBoundary`).
6. **Existence of hyperspecial levels**: that the integral points of a
   reductive `ℤ_(p)`-model form a hyperspecial subgroup in the Bruhat–Tits
   sense. Only the actual subgroup is constructed here.

## 7. Build status at checkpoint B

`lake build` succeeded for
`RequestProject.Concrete.AffineGroupMorphismProperties`,
`RequestProject.Conditional.DerivedCentreReductivity`,
`RequestProject.Conditional.CorrectedHodgeCoverSourceData`,
`RequestProject.Audit.SourceTypeCensus` and `RequestProject.Audit.GateTests`.
No `sorry`, `admit`, `axiom`, `unsafe` or `@[implemented_by]` was introduced;
`vasiu_theorem_6_5_1_1`, `actual_content` and `endpoint_holds` all depend only
on `[propext, Classical.choice, Quot.sound]`.

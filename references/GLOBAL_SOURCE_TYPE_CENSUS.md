# Global source-type census of every registered semantic signature

Date: 2026-08-09.  Toolchain `leanprover/lean4:v4.28.0`, Mathlib as pinned in
`lake-manifest.json`.

## 1. Why this document exists, and what a status means

Until now, source-type fidelity had been audited systematically for exactly one
signature, `VasiuICM.HodgeCoverTheory` (clusters 1–3, see
`SEMANTIC_DEFINITION_SOURCE_FIDELITY.md`).  Every other registered signature was
covered only by a Gate G3 *justification*.

> **A G3 justification means "known and disclosed".  It does not mean
> "source-type faithful".**

Consequently a defect is **never** downgraded here because a G3 justification
exists.  The question asked of every field is only:

> Can the Lean type of this field denote the source object or property it is
> named after?

### 1.1 Classification vocabulary

| status | meaning |
| --- | --- |
| `TYPE_EXACT` | the Lean type can denote the actual source object/property without redesign |
| `TYPE_FAITHFUL_BLUEPRINT` | the mathematics is external, but every object the property depends on is present with the right kind of structure |
| `STRUCTURALLY_REAL_BUT_WRONG_BASE` | the Lean object is an actual mathematical object of the right kind (ring, algebra, Hopf algebra, affine group, closed subgroup), but it lives over a base ring/scheme the source does not use for it, so its type still cannot denote the source object (added 2026-08-10, see `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`) |
| `SOURCE_ROLE_CONFLATION` | the Lean field is an actual mathematical object of the right kind, but one carrier has been given the roles the source assigns to two different objects, so the defect cannot be repaired by re-basing a single field (added 2026-08-12, see `AE3_R0_R_GENERIC_ROLE_AUDIT.md`) |
| `SOURCE_INDEXED_BUT_UNDER_TYPED` | the field mentions the right names/letters, but their types are too weak (e.g. abstract group points instead of an algebraic group) |
| `DETACHED_SEMANTIC_PREDICATE` | the caller chooses a predicate whose arguments do not determine the source property |
| `BARE_PROP_PLACEHOLDER` | the structure contains a proposition and its own witness instead of a typed source statement |
| `CONCLUSION_EQUIVALENT_INTERFACE` | the source package directly contains the result the endpoint claims to derive |

Severity ordering used for the *governing* status of a signature:

```text
TYPE_EXACT
  < TYPE_FAITHFUL_BLUEPRINT
  < STRUCTURALLY_REAL_BUT_WRONG_BASE
  < SOURCE_ROLE_CONFLATION
  < SOURCE_INDEXED_BUT_UNDER_TYPED
  < DETACHED_SEMANTIC_PREDICATE
  < BARE_PROP_PLACEHOLDER, CONCLUSION_EQUIVALENT_INTERFACE
```

The distinction between the middle two matters: an *under-typed* field names the
right objects but gives them too little structure, whereas a *detached* field's
argument list does not even mention the objects the property depends on, so a
caller may satisfy it by a proposition about something else entirely.

### 1.2 Machine-readable form

Each signature carries

```lean
@[moonenv_source_type_status STATUS "…reason…"]
```

attached in `RequestProject/Audit/SourceTypeCensus.lean` (permitted statuses:
`Moonenv.sourceTypeStatuses`).  **`SOURCE_ROLE_CONFLATION` is, as of
2026-08-12, a documentation-level status only**: the `R₀`/`R`/`K` audit round
was explicitly audit-only and registered no new attribute, so the string is not
yet a member of `Moonenv.sourceTypeStatuses`.  It must be added there by the
implementation round that acts on `AE3_R0_R_GENERIC_ROLE_AUDIT.md`.  The generated report `AUDIT/gate_report.md` ends
with a table listing the status of every registered semantic signature, produced
by `Moonenv.sourceTypeCensusSection`; a signature that has not been classified
is printed as `UNCLASSIFIED`.  The attribute is *governance metadata*: it
changes no gate severity and proves nothing.

### 1.3 Scope

Audited: the nine signatures named in the task, plus every structure carrying
`@[moonenv_semantic_field_justification]`, plus the three AE.3 affine-descent
structures that the justified `QuotientCoverDescentTheorems` depends on
(`LocalAffineGroupDescentData`, `AffineGroupDescentEffectivity`,
`AmalgamatedEmbeddingClosureData`), which are under-typed in the same way and
would otherwise escape the census.

Nothing is repaired in this document.

---

## 2. `VasiuICM.HodgeCoverTheory` — governing status `SOURCE_INDEXED_BUT_UNDER_TYPED`

File: `RequestProject/Conditional/HodgeCoverTheory.lean`.

| field | status | note |
| --- | --- | --- |
| `ShimuraDatum : Type u` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | a Shimura datum is a pair `(G, X)` with `G` a reductive ℚ-group and `X` a `G(ℝ)`-conjugacy class of morphisms `𝕊 → G_ℝ`; an arbitrary type carries none of that |
| `IsHodgeDatum : (G : Type u) → [Group G] → ShimuraDatum → Prop` | `DETACHED_SEMANTIC_PREDICATE` | the arguments are an abstract group and an arbitrary datum token, which cannot determine Deligne's axioms |
| `AdjointGroup`, `adjointGroup`, `DerivedGroup`, `derivedGroup` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | `G^ad` and `G^der` are ℚ-group constructions; here they are caller-chosen operations `Type u → Type u` on groups of points |
| `AdjointDatum`, `DatumProduct` | `DETACHED_SEMANTIC_PREDICATE` | arbitrary operations on the arbitrary datum type |
| `IsIsogeny : (G →* H) → Prop` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | indexed by an actual homomorphism, but of abstract groups; a points-level proxy is provably wrong in both directions (`SL₂ → PGL₂` on ℚ-points is neither surjective nor of finite kernel) |
| `IsCentralExtension` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | same |
| `ReflexField`, `ToricReflexField : ShimuraDatum → ReflexNumberField` | `TYPE_FAITHFUL_BLUEPRINT` | **repaired in cluster 3**: the codomain is a finite intermediate field of one fixed `AlgebraicClosure ℚ`; only the *value* is external because `X` and `[μ_X]` are not formalized. The argument type is still the under-typed `ShimuraDatum` |
| `reflexFieldCompatibility` (in `GoodHodgeCoverData`) | `TYPE_EXACT` | an equality of actual subfields, with `·` the lattice join `ReflexNumberField.composite`; `E(G,X) ≤ E(cover)` and `E(toric) ≤ E(cover)` are theorems |
| `IntegralModel : Type u → ℕ → Type u`, `IsIntegralModel`, `IsUnramified` | `DETACHED_SEMANTIC_PREDICATE` | an integral model is a `ℤ_(p)`-scheme with generic fibre the given variety; the arguments here are a group of points and a natural number |
| `HyperspecialLevel`, `IsLevelCompatible` | `DETACHED_SEMANTIC_PREDICATE` | a hyperspecial subgroup lives in `G(ℚ_p)`; nothing here mentions `ℚ_p` |
| `IsReductiveZariskiClosureWithRespectTo` | `TYPE_FAITHFUL_BLUEPRINT` | **repaired in cluster 2**: indexed by `GoodLatticeSourceContext p hp G`, which carries `(G, f, W, ψ, L)` with `ψ` an actual perfect alternating ℚ-form, `f : G →* GSp(W,ψ)` injective, and `L` an actual `ℤ_(p)`-lattice. Only reductivity of the closure is external — and that genuinely needs group schemes |
| `IsGoodEmbeddingWithRespectTo` | `TYPE_FAITHFUL_BLUEPRINT` | indexed by the lattice-free `SymplecticEmbeddingContext`, matching Vasiu §5.8.1 |
| `IsGoodLatticeWithRespectTo` (definition, not a field) | `TYPE_EXACT` for conjunct (1) | perfectness of the induced `ℤ_(p)`-form is actual mathematics; conjunct (2) is the external predicate above |
| `reductiveZariskiClosure_segre`, `goodEmbedding_segre` | `TYPE_FAITHFUL_BLUEPRINT` | stability statements indexed by the contexts above |

Blast radius: every Moonen-facing endpoint.  The residual defect is precisely
the algebraic-group carrier; see `Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md`.

---

## 3. `VasiuICM.GoodHodgeCoverData` (output record) — inherited

Not separately registered, but its fields inherit the statuses of §2.  Its
genuinely typed parts are the reflex compatibility (`TYPE_EXACT`), the
`goodLatticeContext` (`TYPE_FAITHFUL_BLUEPRINT`) and the group isomorphism
`adjointGroupIso` (an actual `≃*`, but of abstract groups, hence
`SOURCE_INDEXED_BUT_UNDER_TYPED`).

---

## 4. `VasiuICM.GoodHodgeCoverWeilRestrictionSource` — governing status `SOURCE_INDEXED_BUT_UNDER_TYPED` (field side repaired)

File: `RequestProject/Conditional/GoodHodgeCoverData.lean`.

> **Update (cheap-cluster repair).**  The audit below describes the signature as
> it stood when the census was taken.  The field side has since been repaired;
> the post-repair classification is recorded in §4.1 and in
> `ARCHITECTURE_INVERSION_CHEAP_CLUSTER_REPORT.md`.  The governing status of the
> signature is now `SOURCE_INDEXED_BUT_UNDER_TYPED`, the residual defect being
> the group side only.

### 4.0 Pre-repair audit

```lean
F : Type u
IsTotallyReal : Type u → Prop
F_totallyReal : IsTotallyReal F
SimpleAdjointGroupOverF : Type u
IsAbsolutelySimpleAdjoint : Type u → Prop
WeilRestriction : Type u → Type u → Type u
groupAsWeilRestriction : A.Group ≃ WeilRestriction F SimpleAdjointGroupOverF
IsUnramifiedNumberFieldAt : Type u → ℕ → Prop
```

| field | status | note |
| --- | --- | --- |
| `F : Type u` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | intended: a totally real number field.  A bare type has no field structure, let alone a ℚ-algebra structure or finiteness |
| `IsTotallyReal : Type u → Prop` | `DETACHED_SEMANTIC_PREDICATE` | total reality is a property of a number field (all archimedean places real); a predicate on bare types cannot express it |
| `F_totallyReal` | `BARE_PROP_PLACEHOLDER` in effect | witness of a caller-chosen predicate |
| `SimpleAdjointGroupOverF`, `IsAbsolutelySimpleAdjoint` | `DETACHED_SEMANTIC_PREDICATE` | absolute simplicity of an adjoint group over `F`; neither `F` nor any group structure occurs in the predicate's argument |
| `WeilRestriction : Type u → Type u → Type u` | `DETACHED_SEMANTIC_PREDICATE` | `Res_{F/ℚ}` is a functor on `F`-group schemes; here it is an arbitrary binary type operation, so `groupAsWeilRestriction` is an equivalence of bare types |
| `IsUnramifiedNumberFieldAt : Type u → ℕ → Prop` | `DETACHED_SEMANTIC_PREDICATE` | unramifiedness of `F` at `p` is a statement about `𝓞_F` and the primes over `p` |

**Repairable from Mathlib now, without group schemes:** the field side.  The
pinned Mathlib has `NumberField` (a `Prop`-class on a `Field`) and
`NumberField.IsTotallyReal`; unramifiedness of `F` at a rational prime `p` is
expressible through `Ideal.ramificationIdx` / `Algebra.IsUnramifiedAt` for the
primes of `𝓞_F` over `p`.  Not repairable now: `WeilRestriction` and
`IsAbsolutelySimpleAdjoint`, both of which need the algebraic-group carrier.
This asymmetry is what makes the signature the cheapest repair candidate; see
§13 and `ARCHITECTURE_INVERSION_CHEAP_CLUSTER_REPORT.md`.

### 4.1 Post-repair classification

The field side was migrated to actual Mathlib number-field theory.  The
signature now reads (abridged):

```lean
field : TotallyRealUnramifiedField.{u} A.p
SimpleAdjointGroupOverF : Type u
simpleAdjointGroup : Group SimpleAdjointGroupOverF
IsAbsolutelySimpleAdjointOverF : (H : Type u) → [Group H] → Prop
weilRestriction : Type u → Type u
weilRestrictionGroup : (H : Type u) → [Group H] → Group (weilRestriction H)
groupAsWeilRestriction : A.Group ≃* weilRestriction SimpleAdjointGroupOverF
```

where `TotallyRealUnramifiedField p`
(`RequestProject/Concrete/TotallyRealSourceField.lean`) bundles a `Field`
carrier with `NumberField`, Mathlib's `NumberField.IsTotallyReal`, and
`VasiuICM.IsUnramifiedNumberFieldAt carrier p`.

| field | status | note |
| --- | --- | --- |
| `field : TotallyRealUnramifiedField A.p` | `TYPE_EXACT` | an actual number field; `F := field.carrier` is a `Field` with `NumberField` and `NumberField.IsTotallyReal` instances |
| `field.totallyReal` | `TYPE_EXACT` | Mathlib's `NumberField.IsTotallyReal`, no longer a caller-chosen predicate |
| `field.unramifiedAtP` | `TYPE_FAITHFUL_BLUEPRINT` | `IsUnramifiedNumberFieldAt F p` is defined as `¬ (p : ℤ) ∣ NumberField.discr F`, a genuine statement about `𝓞_F`.  Its Dedekind equivalence with `e(P∣p) = 1` for all `P ∣ p` is classical but is *not* formalized here, so the field is a faithful blueprint rather than the textbook definition |
| `SimpleAdjointGroupOverF`, `simpleAdjointGroup` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | a bare type with a `Group` structure: abstract points, not an `F`-algebraic group |
| `IsAbsolutelySimpleAdjointOverF` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | now a field of *this* structure, hence indexed by the actual `field`, but its argument is still only a group of points |
| `weilRestriction`, `weilRestrictionGroup`, `groupAsWeilRestriction` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | unary operation of the structure (so tied to `field`) rather than an arbitrary binary type operation, and the comparison is now a `≃*` rather than a bare `≃`; the actual `Res_{F/ℚ}` still needs the group carrier |

No endpoint conclusion changed, and no Moonen endpoint was strengthened: the
repair only retypes inputs.  Two non-vacuity witnesses accompany the new
definitions — `rat_isUnramifiedNumberFieldAt` (ℚ is unramified at every prime)
and `exists_ramified_prime_of_one_lt_finrank` (any number field of degree > 1
is ramified somewhere, from `NumberField.abs_discr_gt_two`).

---

## 5. `VasiuICM.ATypePELRefinementData` — governing status `DETACHED_SEMANTIC_PREDICATE`

File: `RequestProject/Conditional/GoodHodgeCoverClassicalCases.lean`.

| field | status | note |
| --- | --- | --- |
| `Endomorphism : Type u`, `endomorphisms : Set Endomorphism`, `commutesWith : H → Endomorphism → Prop` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | in a PEL datum the endomorphisms act on the symplectic space `M`; here they are an abstract type with an abstract commutation relation, not elements of `End M` |
| `PELGroup := {g : H // ∀ e ∈ endomorphisms, commutesWith g e}`, `pelGroup`, `pelToSymplectic` | `TYPE_FAITHFUL_BLUEPRINT` | this *is* the centralizer subtype of the given group, with an actual `Group` structure and an actual `→*`; it is faithful relative to the chosen (under-typed) commutation relation |
| `IsReductiveIntegralGroup : Type u → Prop`, `pelGroup_reductive` | `DETACHED_SEMANTIC_PREDICATE` | reductivity of an integral group scheme, applied to a bare type |
| `PELCarrier := M` | `TYPE_EXACT` | an actual `AddCommGroup` |

---

## 6. `VasiuICM.CorrectedPreabelianSourceData` — governing status `BARE_PROP_PLACEHOLDER`

File: `RequestProject/Conditional/PreabelianCorrectedPassage.lean`.

| field group | status | note |
| --- | --- | --- |
| `adjointDatum` | inherits §2 | |
| `SourceDatum`/`sourceDatum`, `IntermediateDatum`, `TargetPreabelianDatum` (+ witnesses) | `SOURCE_INDEXED_BUT_UNDER_TYPED` | a type together with an inhabitant, standing for a Shimura datum |
| `SourceNormalization`, `TargetNormalization` (+ witnesses) | `SOURCE_INDEXED_BUT_UNDER_TYPED` | the normalization of a `ℤ_(p)`-scheme in a pro-étale cover is a scheme; here an arbitrary type |
| `LevelIndex`, `levelPreorder`, `levelNonempty` | `TYPE_EXACT` | a nonempty preordered index set really is what indexes the level tower |
| `FiniteLevel : LevelIndex → Type u`, `transition` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | the levels are schemes and the transitions are morphisms of schemes; here types and bare functions |
| `IsFiniteEtaleTransition`, `IsCompatibleFamily`, `IsInverseLimit` | `DETACHED_SEMANTIC_PREDICATE` | finite étaleness is a property of a *morphism of schemes*; applied to a function between bare types it can be anything.  Note the arguments are at least the intended ones, but the objects carry no structure that could make the predicate mean finite étaleness |
| `IsProEtaleSourceNormalization`, `IsProEtaleTargetNormalization`, `IsOpenClosedTargetMap` | `DETACHED_SEMANTIC_PREDICATE` | same |
| `LowerIntegralModel`, `IsRegularFormallySmooth` | `DETACHED_SEMANTIC_PREDICATE` | regularity and formal smoothness are properties of a scheme over `ℤ_(p)` |
| `HasSourceExtensionProperty`, `HasTargetExtensionProperty`, `IsSourceSmooth`, `IsTargetSmooth` | `DETACHED_SEMANTIC_PREDICATE` | the Néron-type extension property quantifies over healthy regular schemes; nothing here can express that quantification |
| `IsSourceIntegralCanonicalModel`, `IsTargetIntegralCanonicalModel` | `DETACHED_SEMANTIC_PREDICATE` | this is the very notion the project is about; it is caller-chosen |
| `SourceReflexFieldIdentification`, `SourceHyperspecialIdentification`, `TargetReflexFieldIdentification`, `TargetHyperspecialIdentification` (+ the four witnesses) | `BARE_PROP_PLACEHOLDER` | a `Prop` field with its own witness asserts nothing whatsoever |

**Required classification, per the task:** the four bare identification
propositions stay `BARE_PROP_PLACEHOLDER` until they are replaced by equalities
or properties of actual typed objects.  The normalization/level/model carriers
are classified as **under-typed**, not merely "external geometry": the geometry
being external would be acceptable if the objects carried scheme structure, and
they do not.

---

## 7. `VasiuICM.GSTActualFiniteLevelSupplierTheorem` — governing status `CONCLUSION_EQUIVALENT_INTERFACE`

| field | status | note |
| --- | --- | --- |
| `CanonicalWittLiftDensity : Prop`, `density` | `BARE_PROP_PLACEHOLDER` | |
| `ZariskiNagataPurity : Prop`, `purity` | `BARE_PROP_PLACEHOLDER` | |
| `apply_sourceDerived_chain` | `CONCLUSION_EQUIVALENT_INTERFACE` | takes the two witnesses (both already present in the structure) to finite étaleness of every transition map, i.e. to the conclusion the endpoint derives; the derivation is a projection |

The sibling interfaces of the same file (`FiniteEtaleSystemToProEtaleTheorem`,
`ActualSourceNormalizationDescentTheorems`,
`TargetNormalizationProEtaleOpenClosedTheorem`,
`TargetSmoothOfProEtaleAndSourceSmooth`,
`TargetExtensionPropertyOfFiniteDerivedIsogeny`) have the same shape: an
`apply_theorem` field whose conclusion is the step being "proved".  They are
honest *named external interfaces*, but they must not be read as derivations.

---

## 8. `VasiuICM.GSTResidualDnHActualSourceData` — governing status `BARE_PROP_PLACEHOLDER`

| field | status | note |
| --- | --- | --- |
| `n : ℕ`, `n_ge_four : 4 ≤ n` | `TYPE_EXACT` | the `D_n^H` index restriction is real typed data |
| `SourceCenterCondition`, `ReflexFieldCondition`, `CompatibleHyperspecial` (+ witnesses) | `BARE_PROP_PLACEHOLDER` | |
| `IntermediateHasSameDerivedGroup` (+ witness) | `DETACHED_SEMANTIC_PREDICATE` | a relation between two arbitrary datum types; "same derived group" cannot be expressed without the group carrier |

---

## 9. The AE.3 affine descent layer — governing status `DETACHED_SEMANTIC_PREDICATE` (worst member)

File: `RequestProject/Conditional/AffineAmalgamatedGroup.lean`.

### 9.1 `FiniteAffineAmalgamDiagram` (not registered; audited for context)

`TYPE_EXACT`.  This is genuine Mathlib mathematics: commutative `R`-algebras,
`AlgHom` restrictions, `AlgEquiv` overlap symmetries, a triple-overlap cocycle,
and an internally constructed equalizer `globalCoordinateAlgebra` with a proved
extensionality lemma.  It is the one place in the repository where an affine
descent datum is really present.

### 9.2 `LocalAffineGroupDescentData` — **migrated**, now `TYPE_EXACT`

#### 9.2.0 Pre-migration audit (retained)

```lean
LocalAffineGroup : D.Index → Type uG
localGroup : ∀ i, Group (LocalAffineGroup i)
localCoordinateRing : D.Index → Type uA
localCoordinateRing_eq : ∀ i, localCoordinateRing i = D.Local i
```

**Question asked by the task: what expresses that the coordinate ring represents
the group?**  Answer: *nothing*.  `localCoordinateRing_eq` is an equality of
types saying the caller's chosen ring is the diagram's local algebra; no field
connects `LocalAffineGroup i` to `D.Local i` at all — no Hopf-algebra structure,
no natural identification of `LocalAffineGroup i` with `Hom_R(D.Local i, −)` on
any test algebra, not even a map in either direction.  The local objects were
therefore abstract groups labelled with an unrelated ring.

#### 9.2.1 Post-migration classification

```lean
LocalAffineGroup : D.Index → AffineGroupHopf.{uR, uA} D.R
localCoordEquiv : ∀ i, D.Local i ≃ₐ[D.R] (LocalAffineGroup i).Coord
```

A local object is now **one** actual affine group scheme of finite type over
`D.R`, represented by its coordinate Hopf algebra; there is no second field from
which an unrelated abstract group could be chosen, and the ordinary group is
derived (`LocalAffineGroupDescentData.localPoints`, i.e.
`AffineGroupHopf.Points`).  `localCoordEquiv` is the identification the old
structure lacked entirely, and it now has consequences — e.g.
`LocalAffineGroupDescentData.local_finiteType` proves that the diagram's local
coordinate algebra is of finite type over `D.R`.

Residual caveat (disclosed, not hidden): `localCoordEquiv` is an `AlgEquiv` and
not a `BialgEquiv`, because the ambient `FiniteAffineAmalgamDiagram` is typed at
the algebra level and `D.Local i` carries no coalgebra structure to compare
with.  The Hopf structure is on `LocalAffineGroup i`, which is the source of
truth; the equivalence transports it.  A regression guard in
`RequestProject/Audit/GateTests.lean` fails the build if `localGroup`,
`localCoordinateRing` or `localCoordinateRing_eq` reappear, or if
`LocalAffineGroup` stops being valued in `AffineGroupHopf`.  See
`PUBLIC_AE3_LOCAL_GROUP_MIGRATION_REPORT.md`.

### 9.3 `AffineGroupDescentEffectivity` — **migrated**, now `TYPE_EXACT`

#### 9.3.0 Pre-migration audit (retained)

```lean
DescendedAffineGroup : Type uG
descendedGroup : Group DescendedAffineGroup
coordinateRing : Subring (∀ i, D.Local i) := D.globalCoordinateAlgebra
coordinateRing_eq : coordinateRing = D.globalCoordinateAlgebra
localPullback : ∀ i, DescendedAffineGroup →* L.LocalAffineGroup i
```

Same defect one level up, and it is the decisive one: *effectivity of the
descent* is exactly the assertion that the equalizer algebra represents a group
whose local pullbacks are the given ones.  The structure stated the equalizer
equality and the existence of group homomorphisms, but never that the descended
group is represented by `coordinateRing`.

#### 9.3.1 Post-migration classification

```lean
DescendedAffineGroup : AffineGroupHopf D.R
coordinateEquiv : D.Equalizer ≃ₐ[D.R] DescendedAffineGroup.Coord
localPullback : ∀ i, AffineGroupHopf.Hom (L.LocalAffineGroup i) DescendedAffineGroup
localPullback_coord : ∀ i a, localPullback i (coordinateEquiv a)
                        = L.localCoordEquiv i (D.equalizerEval i a)
```

The descended object is now one represented affine group, and `coordinateEquiv`
says its coordinate algebra *is* the compatible-family equalizer
`D.Equalizer = ↥D.globalCoordinateSubalgebra` (the `Subalgebra` refinement of the
existing `globalCoordinateAlgebra` subring; `coe_globalCoordinateSubalgebra`
proves they have the same elements).  Effectivity of the descent is exactly the
inhabitedness of this structure: an `AffineGroupHopf` cannot be produced without
an actual Hopf structure on the equalizer and an actual finite-type proof, which
are precisely the two genuinely nonformal descent inputs identified by the pilot.
No detached `IsRepresentable` / `IsAffine` / `IsFiniteType` field was introduced
in their place, and a regression guard forbids one.

The local pullbacks are morphisms of affine groups `G_i → G`, contravariantly
bialgebra maps `O(G) → O(G_i)`, and `localPullback_coord` pins their underlying
algebra map to the actual evaluation of a compatible family at the chart.  Maps
on points are derived (`localPointsMap`, from `AffineGroupHopf.Hom.pointsMap`),
not assumed.  Consequences now statable: `descended_finiteType`.

### 9.4 `QuotientCoverDescentTheorems` — **migrated**, now `TYPE_FAITHFUL_BLUEPRINT`

After the migration, `IsSmoothAffineGroup` and `IsReductiveAffineGroup` have
type `AffineGroupHopf D.R → Prop`, and *both* the local groups and the descended
group are objects of that type, so every argument of the predicates is a real
affine group scheme.  No bare-type smoothness or reductivity predicate remains.
What is still external is the mathematics: the predicates themselves are
supplied by the caller, so the status is `TYPE_FAITHFUL_BLUEPRINT` rather than
`TYPE_EXACT`.  The secondary defect below is unchanged.

The pre-migration reading, retained: `IsSmoothAffineGroup`,
`IsReductiveAffineGroup : Type uG → Prop` were predicates
on bare types.  Additionally the structure carries `localSmooth`/`localReductive`
*and* the local-to-global implications, so
`descendedAffineGroup_smooth_reductive` is a projection of its own hypotheses
(`CONCLUSION_EQUIVALENT_INTERFACE` as a secondary classification).

### 9.5 `AmalgamatedEmbeddingClosureData` — **migrated**, now `TYPE_EXACT`

#### 9.5.0 Pre-migration audit (retained)

```lean
AmbientGL : Type uA
embedding : E.DescendedAffineGroup → AmbientGL
SchematicClosure : Set AmbientGL
closureMinimality : SchematicClosure ⊆ groupImage
flatGenericDensity : groupImage ⊆ SchematicClosure
```

**`SchematicClosure : Set AmbientGL` was not literally a schematic closure.**  A
schematic closure is the scheme-theoretic closure of a flat subgroup scheme of
`GL_M` over a base, defined by the ideal of sections vanishing on the generic
fibre; a subset of an arbitrary type carries no scheme, no flatness and no group
structure, and `embedding` was a bare function rather than a closed immersion.
The theorem `amalgamatedGroup_eq_schematicClosure` was an equality of *subsets*,
obtained by antisymmetry from two caller-supplied inclusions — an equality the
caller could arrange by choosing the same subset twice.

#### 9.5.1 Post-migration classification

```lean
K : Type uR                       -- fraction field of the base
ambient : AffineGroupHopf.{uR, uG} D.R
descendedIdeal : HopfIdeal D.R ambient.Coord
descendedCoordEquiv :
  (ambient.Coord ⧸ descendedIdeal.toIdeal) ≃ₐc[D.R] E.DescendedAffineGroup.Coord
[descendedFlat : Module.Flat D.R (ambient.Coord ⧸ descendedIdeal.toIdeal)]
genericIdeal : HopfIdeal K (ambient.genericFibre K).Coord
genericFibre_eq_original :
  Ideal.map (ambient.toGenericFibre K) descendedIdeal.toIdeal = genericIdeal.toIdeal
```

| field | status | note |
| --- | --- | --- |
| `K`, `fieldK`, `algebraRK`, `fractionRingRK`, `domainR`, `noetherianR` | `TYPE_EXACT` | the actual Mathlib fraction-field and noetherian-domain notions |
| `ambient` | `TYPE_EXACT` | an actual affine group scheme of finite type over the base, given by its coordinate Hopf algebra |
| `descendedIdeal`, `descendedCoordEquiv` | `TYPE_EXACT` | the amalgamated group is an actual closed subgroup of `ambient`, identified with the descended affine group of §9.3 **as an affine group**: `descendedCoordEquiv` is a `BialgEquiv` (`≃ₐc[D.R]`), not a bare `AlgEquiv`, which would identify only the underlying affine schemes and could fail to preserve comultiplication/counit/antipode.  The algebra-level equivalence needed by the quotient lemmas is derived (`descendedCoordAlgEquiv`) |
| `descendedFlat` | `TYPE_EXACT` | Vasiu §4.3.7(3)'s separate flatness requirement, as `Module.Flat` |
| `genericIdeal`, `genericFibre_eq_original` | `TYPE_EXACT` | the generic fibre is the *constructed* base change `ambient ×_R K`, and the generic-fibre subgroup an actual Hopf ideal of its coordinate algebra |

The schematic closure is no longer a field at all: it is the contracted ideal
`O(ambient) ∩ J` of `GenericFibreSubgroupData.contractedIdeal`, and

```lean
theorem amalgamatedGroup_eq_schematicClosure :
    C.descendedIdeal.toIdeal = C.closureInput.contractedIdeal
```

is *proved* from flatness plus the generic-fibre identity via
`GenericFibreSubgroupData.eq_contractedIdeal_of_flat`.  The two open layers of
`RequestProject/Open/FlatSchematicClosureTarget.lean` that this datum reaches —
coideal descent and flatness of the closure — are consequently *discharged*
(`contractedClosure`, `flatClosure`), and the closure is available as an actual
affine group (`schematicClosureGroup`) and an actual closed subgroup
(`schematicClosureSubgroup`) whose inclusion is injective on all algebra-valued
points.  Fibre reductivity of the closure remains external, as it must: the
project has no definition of a reductive group scheme.  See
`PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`.

**Scope of the `TYPE_EXACT` classification.**  It says that every object and
property of this datum is now properly typed.  It does **not** say that the hard
AE.3 flat-closure theorem has been proved from generic-fibre data alone.  The
package still *supplies* the difficult geometric inputs — `descendedIdeal` (an
actual Hopf closed-subgroup realization of the descended group inside
`ambient`), `descendedFlat` (flatness of that quotient over the base) and
`genericFibre_eq_original` (the prescribed generic-fibre identity).  The honest
summary is:

> The set-theoretic closure placeholder has been eliminated.  Relative to an
> actual Hopf closed-subgroup realization of the descended group, its flatness,
> and the prescribed generic-fibre identity, the equality with the schematic
> closure is now a theorem by extension–contraction and saturation.

and

> Coideal descent is not proved from contraction alone; it is supplied through
> the actual descended Hopf ideal and transported across the proved closure
> equality.

So `AmalgamatedEmbeddingClosureData` is *type-faithful*, and must not be
described as a first-principles proof of flat closure.

---

## 10. `VasiuICM.VasiuAE3ActualSourceData` — governing status `SOURCE_INDEXED_BUT_UNDER_TYPED`

File: `RequestProject/Conditional/VasiuAE3ActualSourceData.lean`.  This is the
most mixed signature in the repository.

| field group | status | note |
| --- | --- | --- |
| `R₀`, `R`, `commRingR₀`, `domainR₀`, `localR₀`, `noetherianR₀`, `commRingR`, `domainR`, `localR` | `TYPE_EXACT` | actual Mathlib ring-theoretic structure |
| `strictHenselizationMap`, `henselianR`, `strictHenselization_isLocalHom`, `residueField_sepClosed` | `TYPE_EXACT` | strict henselization spelled out with Mathlib notions rather than a caller-selected predicate |
| `M`, `addCommGroupM`, `moduleM`, `finiteM`, `freeM` | `TYPE_EXACT` | |
| `projector`, `projector_idempotent`, `ProjectorLie`, `projectorLie_eq_range` | `TYPE_EXACT` | an actual idempotent endomorphism and the actual range submodule |
| `nilradical`, `nilpotenceExponent`, `nilradical_nilpotent` | ~~`TYPE_EXACT`~~ → `STRUCTURALLY_REAL_BUT_WRONG_BASE` (2026-08-10) | an actual nilpotent ideal, but of `R`; the source's thickening step uses `N := nilradical(R_12)` with `R_12 = R/(I_1+I_2)` |
| `Index`, `indexFintype`, `indexDecidableEq` | `TYPE_EXACT` | |
| `quotientIdeal` | ~~`TYPE_EXACT`~~ → `STRUCTURALLY_REAL_BUT_WRONG_BASE` (2026-08-10) | an actual `Ideal R`, but nothing requires it to be an intersection of codimension-zero primes, nothing requires `⋂_i I_i = ⊥`, and it is consumed nowhere; an arbitrary ideal is not a source-exact `I_i`, and the component/overlap bases `R/I_i`, `R/(I_i+I_j)` it should generate do not exist yet |
| `LocalCoordinateAlgebra`, `localCommRing`, `localAlgebra`, overlap and triple-overlap algebras with `restrictLeft/Right`, `overlapToTriple…` | ~~`TYPE_EXACT`~~ → `STRUCTURALLY_REAL_BUT_WRONG_BASE` (2026-08-10) | an actual coordinate-algebra descent diagram, but every algebra in it is an `R`-algebra and every restriction an `R`-algebra map; source-faithfully the local chart algebra is an `R/I_i`-algebra, the overlap algebra an `R/(I_i+I_j)`-algebra, and the restrictions are algebra maps over the canonical quotient maps (the triple base `R/(I_i+I_j+I_k)` is a disclosed descent choice, not a quoted Vasiu definition) |
| `K`, `fieldK`, `algebraRK`, `fractionRingRK`, `noetherianR`, `AmbientGroup`, `genericIdeal` | `TYPE_EXACT` (migrated) | the former `GenericGroup`, `AmbientGL` and `genericEmbedding` — two bare types and a bare function — are replaced by an actual `AffineGroupHopf.{u,u} R` and an actual Hopf ideal of the coordinate algebra of the *constructed* generic fibre over the fraction field |
| `genericIdealRadicality : GenericIdealRadicalityHypothesis …` | `TYPE_FAITHFUL_BLUEPRINT` | **not generic-fibre reductivity.**  A named external hypothesis indexed by the actual ambient affine group and the actual generic-fibre Hopf ideal, whose one formal field is that the ideal is radical — the last link of `reductive ⇒ smooth ⇒ reduced ⇒ defining ideal radical`.  It was called `genericReductivity : GenericReductivityHypothesis …` until the post-migration rescue round; that name overstated the semantics, since nothing in the structure constrains root data, unipotent radicals, or any other content of reductivity.  The hypothesis is non-vacuous (radicality fails for `μ_p` in characteristic `p`) and is consumed by `GenericIdealRadicalityHypothesis.genericFibreSubgroup_isReduced` / `VasiuAE3ActualSourceData.genericFibreSubgroup_isReduced`.  Actual reductivity remains Target-O/M external mathematics |
| `schematicClosureIdeal` (derived), `map_schematicClosureIdeal` (theorem) | `TYPE_EXACT` (migrated) | the former `SchematicClosure : Set AmbientGL` and the inclusion `closureContainsGenericImage` are gone: the closure is *constructed* as the contracted ideal and its generic fibre is recovered by theorem, not assumed |
| `AUTss`, `groupAUTss`, `autssActionOnProjectorLie` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | `AUT^{ss}` is a group scheme acting on a Lie algebra; here an abstract group with a bare function action (not even an action homomorphism) |
| `LocalReductiveClosureGroup`, `localGroupCoordEquiv` | ~~`TYPE_EXACT` (migrated)~~ → `STRUCTURALLY_REAL_BUT_WRONG_BASE` (2026-08-10): the objects are real, the base is not.  Vasiu's `H'_i` is a reductive group over `R/I_i`, and `localGroupCoordEquiv` must be an `R/I_i`-algebra equivalence.  Original note: | the §9.2 defect, repaired the same way: `LocalReductiveClosureGroup i : AffineGroupHopf.{u,u} R` is an actual represented affine group and `localGroupCoordEquiv` is an actual `R`-algebra equivalence with `LocalCoordinateAlgebra i`; the old bare type together with `localGroupCoordinateRing` and its type equality are gone |

Downstream (`AE3ActualPairwiseOverlap`, the case-evidence structures): the
overlap objects are `Set`s of bare types and the recovery data are equalities of
those sets, so they inherit `SOURCE_INDEXED_BUT_UNDER_TYPED`; the case-evidence
structures additionally contain a `BigCellRecoveryTheorem` field whose
conclusion is the overlap equality they exist to produce
(`CONCLUSION_EQUIVALENT_INTERFACE`).

### 10.1 Correction, 2026-08-10 — component and overlap bases

Two updates to the paragraph above and to the table.

1. **Partly repaired.**  `AE3ActualPairwiseOverlap.ambientGroup` is no longer a
   bare type and `leftGroup`/`rightGroup` are no longer `Set`s: they are an
   actual `AffineGroupHopf.{u,u} D.R` and two actual
   `AffineGroupHopf.ClosedSubgroup`s (see
   `AE3_PAIRWISE_OVERLAP_GROUP_MIGRATION_REPORT.md`).  That migration stands.
   The reduced-fibre carrier, tori, torus-Lie and root layers of the same
   structure are still `Set`s of bare types and remain
   `SOURCE_INDEXED_BUT_UNDER_TYPED`.

2. **Wrong base.**  The previous statement "the overlap base is `D.R`"
   described the old formal package, not Vasiu's source.  Source fidelity
   requires quotient component bases `R/I_i` and pairwise overlap bases
   `R/(I_i+I_j)`: Vasiu §4.3.6(3) has ideals `I_i ⊂ R`, each an intersection of
   codimension-zero primes with `⋂ I_i = 0`, local reductive closures `H'_i`
   over `R/I_i`, and sets `R_12 := R/(I_1+I_2)` to compare
   `H'_1 ×_{R/I_1} R_12` with `H'_2 ×_{R/I_2} R_12`.  Hence
   `AE3ActualPairwiseOverlap.ambientGroup` is classified
   `STRUCTURALLY_REAL_BUT_WRONG_BASE`: an actual affine group, but over `D.R`
   and caller-selected, where the source object is the base change of the
   global ambient `GL(M)` to `R/(I_i+I_j)`.  The two closed subgroups inherit
   that base defect and are additionally caller-selected where they should be
   constructed base changes of the component groups.

Full analysis and the corrective programme:
`AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`.

### 10.2 Correction, 2026-08-12 — the `R₀` / `R` / `K` source-role conflation

The primary text of Vasiu §4.3.6(3) and §4.3.7(3) is **present** in this
repository (`arXiv-math0307098v1.gz`, decompressed to `Va3_src/Va3_2003.tex`);
§1.1 of `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`, which said otherwise,
is superseded.  §4.3.6(3) is therefore `SOURCE_EXACT`, not
`CHECKED_PARAPHRASE`.  Quoted, it reads: `R` is a *noetherian, reduced,
faithfully flat, local `O`-algebra*, and `R₀ ⊆ R` is a *noetherian, integral,
local `O`-subalgebra with `R = R₀^{sh}`*; the ideals `I_i ⊂ R` are intersections
of codimension-zero primes with `⋂ I_i = 0`.  §4.3.7(3) is the separate integral
remark: `R₀` integral, `𝒦₀ = Frac(R₀)`, generic subgroup `G_{𝒦₀}`, Zariski
closure `G_{R₀}`.

Consequent status changes:

| field(s) | previous | now | reason |
| --- | --- | --- | --- |
| `domainR : IsDomain R` | `TYPE_EXACT` | **`SOURCE_ROLE_CONFLATION`** (new status, §1.1) | the source's `R` is reduced, not integral, and carries `r` codimension-zero components; with `IsDomain R` the source condition on `I_i` collapses to `I_i ∈ {⊥, ⊤}` (`QuotientBaseGeometry.IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top`) |
| `K`, `fieldK`, `algebraRK`, `fractionRingRK` | `TYPE_EXACT` (migrated) | **`SOURCE_ROLE_CONFLATION`** | `IsFractionRing R K` with `K` a field re-derives `IsDomain R` independently of `domainR`.  The source object is `𝒦₀ = Frac(R₀)` (§4.3.7(3)); in §4.3.4–§4.3.6(3) the generic objects are the `π`-localizations `R[1/π]`, `R₀[1/π]`, `(R/I_i)[1/π]`, and the source's own letter `K` means `Frac(O)` |
| `AmbientGroup`, `genericIdeal`, `genericIdealRadicality`, `schematicClosureIdeal`, `map_schematicClosureIdeal` | `TYPE_EXACT` / `TYPE_FAITHFUL_BLUEPRINT` | unchanged **as mathematics**, but re-based: they belong over the integral `R₀`, not over `R` | the contraction layer is a faithful model of §4.3.7(3) over a domain; only the base it is applied to is wrong |
| `R₀`, `domainR₀`, `localR₀`, `noetherianR₀` | `TYPE_EXACT` | `TYPE_EXACT` but **inert** | no generic-fibre object, no module `M₀`, no group `H′₀`, no injectivity of `strictHenselizationMap`; nothing consumes `R₀` |
| `strictHenselizationMap` and companions | `TYPE_EXACT` | `TYPE_FAITHFUL_BLUEPRINT` | the source-exact content "`R₀ ⊆ R` and `R = R₀^{sh}`" is not expressed: injectivity, the universal property, flatness, and `IsReduced R` are all missing |
| `nilradical`, `nilpotenceExponent`, `nilradical_nilpotent` | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | unchanged, **aggravated** | with the source's `R` reduced, an ideal of `R` with `N^n = ⊥` is degenerate; the source's `N` is the nilradical of `R₁₂ = R/(I₁+I₂)` |

New status vocabulary entry, used above:

| status | meaning |
| --- | --- |
| `SOURCE_ROLE_CONFLATION` | the Lean field is an actual mathematical object, but it assigns to one carrier the roles the source gives to two different objects (here: the integral generic base `R₀` and the reduced strict-henselian descent base `R`), so no re-basing of a single field can repair it |

Selected repair route (Route A) and the full role table:
`AE3_R0_R_GENERIC_ROLE_AUDIT.md`.  No Lean object was changed in that round.

---

### 10.3 New declarations, 2026-08-13 — the `O` / `π`-localization base spine

`RequestProject/Conditional/AE3PiLocalizationBase.lean` was added this round.
It introduces new declarations only; **no field of the public corrected-AE.3
package was retyped, and the `Frac(R)` conflation recorded in §10.2 is still
present and still unrepaired.**  Full account:
`AE3_O_PI_LOCALIZATION_IMPLEMENTATION_REPORT.md`.

| declaration(s) | status | reason |
| --- | --- | --- |
| `PiLocalizationBase.PiLocalization`, `R0PiLocalization`, `RPiLocalization`, `componentPiLocalization`, `overlapPiLocalization` | `TYPE_EXACT` | `Localization.Away (algebraMap O · π)` is literally the source's `B[1/π]`; the base rings are the actual `R₀`, `R` and the chart quotients |
| `maximalIdeal_eq_span_of_irreducible`, `irreducible_of_maximalIdeal_eq_span`, `uniformizer_ne_zero`, `uniformizer_not_isUnit` | `TYPE_EXACT` | Vasiu §4.3.4's uniformizer is Mathlib's `Irreducible π`; the maximal-ideal characterisation is derived from `IsDiscreteValuationRing.irreducible_iff_uniformizer`, and no project-local `IsUniformizer` predicate exists |
| `piLocalizationMap`, `r0ToRPiLocalization`, `rToComponentPiLocalization`, `rToOverlapPiLocalization`, `componentToOverlapPiLocalization` | `TYPE_EXACT` | constructions via `IsLocalization.map`; none is a structure field |
| `piLocalizationMap_comp`, `r0_to_r_piLocalization_comm`, `r_to_component_piLocalization_comm`, `r_to_overlap_piLocalization_comm`, `component_to_overlap_piLocalization_comm`, `componentToOverlapPiLocalization_comp_rToComponent` | `TYPE_EXACT` | the localization squares/triangles are theorems, not compatibility data |
| `algebraMap_O_R0_injective_of_faithfullyFlat`, `algebraMap_O_R_injective_of_faithfullyFlat`, `StrictHenselianSourceExtension.algebraMap_injective_of_faithfullyFlat` | `TYPE_EXACT` | the two source faithful-flatness relations (`O → R`, `R₀ → R`) are kept apart, each with its own derived injectivity |
| `StrictHenselianSourceExtension`, `StrictHenselianRLayer` | `TYPE_FAITHFUL_BLUEPRINT` (Target-O external construction boundary) | pinned Mathlib has no strict-henselization object or universal property; the structures carry only fixed standard consequences of the actual `algebraMap R₀ R` (injective, local, faithfully flat) and of `R` (`HenselianLocalRing`, `IsSepClosed (ResidueField R)`).  No map field, no provenance string, no caller-selected predicate |

The reduced base layer of this module carries **no** `IsDomain R`, `Field R` or
`IsFractionRing R _`, and no declaration of the module mentions
`IsFractionRing`; a regression guard in `RequestProject/Audit/GateTests.lean`
fails the build if any of that changes, or if a project-local `IsUniformizer`
predicate is introduced.

## 11. `VasiuICM.DerivedCentreGeometry` — governing status `DETACHED_SEMANTIC_PREDICATE`

File: `RequestProject/Conditional/DerivedCentreReductivity.lean`.

Every field is caller-chosen over an arbitrary `GroupScheme : Type uG` with an
arbitrary `Morphism` family: `Reductive`, `FiniteFlatCentralSubgroup`, `Proper`,
`FibrewiseClosedImmersion`, `FiniteClosedImmersion`, `SameGenericImage`,
`Isomorphism`, `CharacterKernelIsIntersection`, `CanonicalMapToClosure`,
`IsCentralQuotient`, `product`, `quotient`.  In particular `Isomorphism f` does
not entail that `f` is invertible, and `quotient A C` need not be a quotient of
anything.  `StandardTheorems` is a package of `apply`-style implications between
these predicates, so the Lemma 3.1.6 endpoint is a chain of projections through
them (`CONCLUSION_EQUIVALENT_INTERFACE` as a secondary classification).

The exception: `SplitTorusCharacterMap` and its diagonalizable-kernel theorem
interface are indexed by actual character data, and are
`TYPE_FAITHFUL_BLUEPRINT`.

---

## 12. Summary table

| signature | governing status | secondary defects |
| --- | --- | --- |
| `HodgeCoverTheory` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | several detached predicates (`IsHodgeDatum`, integral models, levels) |
| `GoodHodgeCoverWeilRestrictionSource` | `SOURCE_INDEXED_BUT_UNDER_TYPED` (after the §4.1 repair; `DETACHED_SEMANTIC_PREDICATE` as first audited) | field side now `TYPE_EXACT`/blueprint; group side and Weil restriction under-typed |
| `ATypePELRefinementData` | `DETACHED_SEMANTIC_PREDICATE` | endomorphism layer under-typed |
| `CorrectedPreabelianSourceData` | `BARE_PROP_PLACEHOLDER` (×4) | all carriers under-typed; all geometric predicates detached |
| `GSTActualFiniteLevelSupplierTheorem` | `CONCLUSION_EQUIVALENT_INTERFACE` | two bare `Prop`s with witnesses |
| `GSTResidualDnHActualSourceData` | `BARE_PROP_PLACEHOLDER` (×3) | one detached relation |
| `LocalAffineGroupDescentData` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | no representability relation |
| `AffineGroupDescentEffectivity` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | effectivity not expressed |
| `QuotientCoverDescentTheorems` | `DETACHED_SEMANTIC_PREDICATE` | conclusion-equivalent |
| `AmalgamatedEmbeddingClosureData` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | `SchematicClosure` is a `Set` |
| `VasiuAE3ActualSourceData` | `SOURCE_INDEXED_BUT_UNDER_TYPED` | `TYPE_EXACT` ring/module/projector layer; `AUT^{ss}` layer under-typed; **and (2026-08-10) the component/overlap/triple algebras, the local closure groups, `quotientIdeal` and `nilradical` are `STRUCTURALLY_REAL_BUT_WRONG_BASE` — they sit over `R` instead of `R/I_i`, `R/(I_i+I_j)`, `R/(I_i+I_j+I_k)`; see §10.1** |
| `DerivedCentreGeometry` | `DETACHED_SEMANTIC_PREDICATE` | conclusion-equivalent standard theorems |

---

## 12a. Implementation checkpoint for the affine-group carrier

This section supersedes any earlier statement in this document that the
Hopf-algebra carrier or the AE.3 Hopf representability pilot is future work.

```text
Q-affine-group Hopf carrier foundation: IMPLEMENTED
functor of points:                      IMPLEMENTED
AE.3 Hopf representability pilot:       IMPLEMENTED
Hopf ideals / quotient Hopf algebras:   IMPLEMENTED
closed subgroups / kernels:             IMPLEMENTED
affine-group base change / generic fibre: IMPLEMENTED
generic-fibre extension-contraction:    IMPLEMENTED
public AE.3 diagram migration:          DONE (local groups, descended group,
                                              ambient group, closure data)
flat schematic closure:                 OPEN as source mathematics (flatness,
                                              fibre reductivity remain external
                                              inputs)
```

**Status update (2026-08-10).**  The two "NOT YET DONE" / "unchanged" lines that
stood here and in the priority table below have been superseded: rows 3 and 4 of
§13 are now migrated, see §9.2–§9.5 and
`PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`.  The paragraph immediately
following is retained as a dated historical record of the state before that
migration.

The two new modules are `RequestProject/Concrete/AffineGroupBaseChange.lean`
(base change of affine groups, morphisms, Hopf ideals and closed subgroups; the
point universal property; the generic fibre `G ×_R K`) and
`RequestProject/Concrete/GenericFibreLocalization.lean` (`K ⊗[R] A` as a
localization of the `R`-module `A`, extension–contraction, saturation).

What this did **not** change *at the time* (historical, superseded):
`LocalAffineGroupDescentData` (§9.2) and `AffineGroupDescentEffectivity` (§9.3)
kept their classification `SOURCE_INDEXED_BUT_UNDER_TYPED`, because the public
signatures still carried detached abstract `Group` objects.  Both are now
`TYPE_EXACT`; see §9.2–§9.3.

Gate/warning language: `semantic gates: 0 warnings;` the full Lean build still
emits ordinary linter/deprecation warnings that are outside Target H.

## 13. Priority table (end product)

Severity of type defect is as in §1.1; blast radius counts the endpoints that
would have to change; Mathlib implementability is judged against the pinned
version.

| # | cluster / signature | severity of type defect | blast radius | Mathlib implementability | recommended order |
| --- | --- | --- | --- | --- | --- |
| 1 | `GoodHodgeCoverWeilRestrictionSource.F` and its two field-theoretic predicates | detached (field side) | small: one structure, no endpoint conclusion changes | **high** for the field side (`NumberField`, `NumberField.IsTotallyReal`, discriminant divisibility); nil for `WeilRestriction` | **done** — repaired, see §4.1 and `ARCHITECTURE_INVERSION_CHEAP_CLUSTER_REPORT.md` |
| 2 | the ℚ-algebraic-group carrier shared by `HodgeCoverTheory`, AE.3 (§9) and `DerivedCentreGeometry` | under-typed / detached | very large: the whole Moonen layer | medium-to-low; needs a Hopf-algebra or functor-of-points carrier built locally | **carrier built** — `AffineGroupHopf` + points + Hopf ideals + quotients + closed subgroups/kernels are IMPLEMENTED (§12a); what remains is migrating the public signatures onto it |
| 3 | AE.3 representability (`LocalAffineGroupDescentData`, `AffineGroupDescentEffectivity`) | under-typed | medium: AE.3 descent endpoints | the pilot `AE3AffineGroupHopfPilot` shows it is implementable; the coordinate-algebra half already exists (`FiniteAffineAmalgamDiagram`) | **done** — migrated, both are now `TYPE_EXACT` (§9.2–§9.3) |
| 4 | `AmalgamatedEmbeddingClosureData.SchematicClosure`, `VasiuAE3ActualSourceData.SchematicClosure` | under-typed | medium | base change of affine groups now exists (`AffineGroupBaseChange`), as does generic-fibre extension–contraction (`GenericFibreLocalization`) | **done** — migrated (§9.5, `PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`): the `Set`-valued field is gone, the closure is the contracted ideal and the closure equality is a theorem.  Flat schematic closure as *source mathematics* remains OPEN: flatness and fibre reductivity are supplied inputs |
| 4b | inner corrected-AE.3 objects: `AE3ActualPairwiseOverlap` (overlap groups as `Set`s of bare types), `AUTss` | under-typed | medium: AE.3 case analysis | the affine-group layer covers the group side; reduction, tori and root data are missing | **first now** — priority order in `POST_PUBLIC_AE3_HOSTILE_AUDIT.md` |
| 5 | `DerivedCentreGeometry` | detached | medium: Lemma 3.1.6 endpoint | blocked on #2 and on quotients by finite flat central subgroups (absent) | fifth |
| 6 | `CorrectedPreabelianSourceData` carriers and the four bare identifications | bare `Prop` / detached | large: residual preabelian endpoints | low: needs `ℤ_(p)`-schemes, normalizations, pro-étale covers | sixth |
| 7 | `GSTActualFiniteLevelSupplierTheorem`, `GSTResidualDnHActualSourceData` | conclusion-equivalent / bare `Prop` | large | low; but the bare `Prop`s can be *re-indexed* to the objects they concern as soon as #6 has typed carriers | seventh |
| 8 | `ATypePELRefinementData` endomorphism layer | detached | small | medium: `Endomorphism` could become a subalgebra of `Module.End` acting on `M`, independently of #2 | opportunistic — cheap, but low value until #2 |

No cluster is implemented in this document.

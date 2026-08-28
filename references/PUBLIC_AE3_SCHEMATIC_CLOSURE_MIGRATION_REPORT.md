# Public AE.3 schematic-closure migration report

Date: 2026-08-10.  Files:
`RequestProject/Conditional/AffineAmalgamatedGroup.lean`,
`RequestProject/Conditional/VasiuAE3ActualSourceData.lean`,
`RequestProject/Open/FlatSchematicClosureTarget.lean`,
`RequestProject/Concrete/HopfIdeal.lean`,
`RequestProject/Audit/TrivialAE3Model.lean`,
`RequestProject/Audit/GateTests.lean`,
`RequestProject/Audit/SourceTypeCensus.lean`.

This report records the migration of the public corrected-AE.3 embedding and
schematic-closure layer from set-theoretic placeholders to actual affine groups
and Hopf closed subgroups, and the two semantic repairs made afterwards.

---

## 1. Retired fields

Removed from
`VasiuICM.FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData`:

```text
AmbientGL              : Type uA
embedding              : E.descendedPoints D.R → AmbientGL
GenericGroup           : Type uA
genericFibre           : E.descendedPoints D.R → GenericGroup
originalGenericGroup   : Set GenericGroup
genericFibre_eq_original : Set.range genericFibre = originalGenericGroup
SchematicClosure       : Set AmbientGL
groupImage             : Set AmbientGL := Set.range embedding
closureMinimality      : SchematicClosure ⊆ groupImage
flatGenericDensity     : groupImage ⊆ SchematicClosure
```

Removed from `VasiuICM.VasiuAE3ActualSourceData`:

```text
AmbientGL                    : Type u
GenericGroup                 : Type u
genericEmbedding             : GenericGroup → AmbientGL
SchematicClosure             : Set AmbientGL
closureContainsGenericImage  : … ⊆ …
```

(`genericFibre_eq_original` survives *as a name*, but with a completely
different, typed statement; see §2.)

The old layer was entirely set-theoretic: the ambient `GL` was a bare type, the
schematic closure a bare subset of it with no scheme structure, and "the group
is its closure" was the antisymmetry of two caller-supplied inclusions of chosen
subsets — an equality the caller could arrange by choosing the same subset
twice.

A regression in `RequestProject/Audit/GateTests.lean` fails the build if any of
these names reappears as a field of either structure.

## 2. New actual objects

```lean
ambient          : AffineGroupHopf.{uR, uG} D.R
descendedIdeal   : HopfIdeal D.R ambient.Coord
descendedCoordEquiv :
  (ambient.Coord ⧸ descendedIdeal.toIdeal) ≃ₐc[D.R] E.DescendedAffineGroup.Coord
[descendedFlat : Module.Flat D.R (ambient.Coord ⧸ descendedIdeal.toIdeal)]
genericIdeal     : HopfIdeal K (ambient.genericFibre K).Coord
genericFibre_eq_original :
  Ideal.map (ambient.toGenericFibre K) descendedIdeal.toIdeal = genericIdeal.toIdeal
```

* `ambient` is an **actual affine group scheme of finite type** over the base,
  given by its coordinate Hopf algebra.
* The amalgamated group is an **actual closed subgroup** of it: a `HopfIdeal`
  with all three defining conditions (coideal, counit vanishing, antipode
  stability).
* The generic fibre is the **constructed** base change `ambient ×_{D.R} K` of
  `RequestProject/Concrete/AffineGroupBaseChange.lean`, not a supplied Hopf
  algebra, and the generic-fibre subgroup is an actual Hopf ideal of its
  coordinate algebra.
* The schematic closure is **not a datum**: it is the contracted ideal
  `O(ambient) ∩ J` (`GenericFibreSubgroupData.contractedIdeal`), from which
  `schematicClosureGroup : AffineGroupHopf D.R` and
  `schematicClosureSubgroup : ambient.ClosedSubgroup` are constructed.
* Flatness of the descended quotient is an explicit `Module.Flat` input, in
  line with Vasiu §4.3.7(3)'s insistence that flatness is a separate
  requirement.

The corresponding source-package fields are `AmbientGroup : AffineGroupHopf`,
`genericIdeal : HopfIdeal K (AmbientGroup.genericFibre K).Coord`, and the
*constructed* `schematicClosureIdeal`.

## 3. What is now a theorem

| statement | name |
| --- | --- |
| generic-fibre recovery `I·O(G_K) = J` | `GenericFibreSubgroupData.map_contractedIdeal_eq`, `VasiuAE3ActualSourceData.map_schematicClosureIdeal` |
| schematic-closure minimality: any ideal with the same generic fibre and flat quotient equals the contraction | `GenericFibreSubgroupData.eq_contractedIdeal_of_flat`, `FlatClosureGroupData.unique_of_same_generic_fibre` |
| equality of the descended ideal with the contracted closure ideal | `AmalgamatedEmbeddingClosureData.amalgamatedGroup_eq_schematicClosure` |
| counit contraction `ε(I) = 0` | `GenericFibreSubgroupData.counit_eq_zero_of_mem_contractedIdeal` |
| antipode contraction `S(I) ⊆ I` | `GenericFibreSubgroupData.antipode_mem_contractedIdeal` |
| torsion-freeness / saturation of the contraction | `GenericFibreSubgroupData.smul_mem_contractedIdeal_iff` |
| the closure quotient injects into the generic quotient | `GenericFibreSubgroupData.closureQuotientMap_injective` |
| the closure is embedded in the ambient group on all algebra-valued points | `AmalgamatedEmbeddingClosureData.schematicClosure_embedding_injective` |
| the closure and the descended group are the same closed subgroup / the same affine group | `contractedClosure_toHopfIdeal_eq`, `descendedCoordEquivClosure` |
| generic-fibre subgroup has reduced coordinate algebra | `VasiuAE3ActualSourceData.genericFibreSubgroup_isReduced` |

The two open layers of `RequestProject/Open/FlatSchematicClosureTarget.lean`
that this datum reaches — coideal descent and flatness of the closure — are
*discharged* for it (`contractedClosure`, `flatClosure`).

## 4. What remains external

Nothing in this migration proves the hard geometry.  The following remain
external standard/source inputs:

* existence of the descended Hopf closed-subgroup realization (`descendedIdeal`
  together with `descendedCoordEquiv`);
* flatness of that descended quotient (`descendedFlat`);
* the generic-fibre comparison supplied by descent
  (`genericFibre_eq_original`);
* reductivity and smoothness semantics and their descent
  (`QuotientCoverDescentTheorems.IsSmoothAffineGroup`,
  `IsReductiveAffineGroup` are still caller-supplied predicates, albeit of
  actual affine groups);
* fibre reductivity where used
  (`ReductiveClosureTarget.closure_fibre_reductive`).

**Honest wording, to be used everywhere:**

> The set-theoretic closure placeholder has been eliminated.  Relative to an
> actual Hopf closed-subgroup realization of the descended group, its flatness,
> and the prescribed generic-fibre identity, the equality with the schematic
> closure is now a theorem by extension–contraction and saturation.

and

> Coideal descent is not proved from contraction alone; it is supplied through
> the actual descended Hopf ideal and transported across the proved closure
> equality.

`AmalgamatedEmbeddingClosureData` may therefore be called **type-faithful** —
all of its objects and properties are now properly typed — but it must **not**
be described as a first-principles proof of flat schematic closure.

## 5. The `descendedCoordEquiv` Hopf-equivalence repair

The migrated structure originally identified the closed subgroup with the
descended affine group by a bare algebra equivalence

```lean
descendedCoordEquiv :
  (ambient.Coord ⧸ descendedIdeal.toIdeal) ≃ₐ[D.R] E.DescendedAffineGroup.Coord
```

while the documentation claimed that the closed subgroup cut out by
`descendedIdeal` *is* the descended affine group.  An `AlgEquiv` does not state
that: both sides are coordinate **Hopf** algebras, and an algebra equivalence
identifies only the underlying affine schemes — it may fail to intertwine the
comultiplications and counits, hence may not be an isomorphism of affine groups.

The field is now the actual bialgebra equivalence

```lean
descendedCoordEquiv :
  (ambient.Coord ⧸ descendedIdeal.toIdeal) ≃ₐc[D.R] E.DescendedAffineGroup.Coord
```

(compatibility with the antipodes is then automatic, an antipode being
determined by the bialgebra structure).  No caller-selected proposition
asserting that an `AlgEquiv` preserves the Hopf structure was added.

Consequences:

* `descendedCoordAlgEquiv` **derives** the algebra-level equivalence, for the
  quotient/minimality lemmas that need only the algebra structure;
* `contractedClosure_toHopfIdeal_eq` upgrades the ideal equality
  `amalgamatedGroup_eq_schematicClosure` to equality of the defining *Hopf*
  ideals;
* `descendedCoordEquivClosure` — the declaration whose prose says the
  amalgamated group and the schematic closure are the same object — is now
  `≃ₐc[D.R]` as well, built from `HopfIdeal.quotientCongrBialg` (new in
  `RequestProject/Concrete/HopfIdeal.lean`) and the field;
* the trivial model supplies `HopfIdeal.botQuotientBialgEquiv`, the bialgebra
  form of "quotient by the zero Hopf ideal", instead of `AlgEquiv.quotientBot`;
* a gate regression in `RequestProject/Audit/GateTests.lean` fails the build if
  `descendedCoordEquiv` or `descendedCoordEquivClosure` stops mentioning
  `BialgEquiv`, or if `descendedCoordAlgEquiv` /
  `contractedClosure_toHopfIdeal_eq` disappear.

The other public affine-group identifications were re-inspected in the same
pass.  `VasiuAE3ActualStandardDescentTheorems.localGroups_eq_source` and
`ambient_eq_source` were already `≃ₐc[D.R]`.
`LocalAffineGroupDescentData.localCoordEquiv` and
`AffineGroupDescentEffectivity.coordinateEquiv` remain `AlgEquiv`, and this is
correct rather than a weakening: their left-hand sides (`D.Local i`, the
equalizer `D.Equalizer`) are objects of a diagram typed at the *algebra* level
and carry no coalgebra structure to compare with; their docstrings say so, and
the Hopf structure lives on the affine-group side, which is the source of truth.

## 6. Scope repair: radicality is not reductivity

`GenericReductivityHypothesis` contained exactly one formal field,
`genericIdeal_isRadical`, and nothing else.  The name overstated the semantics:
no root datum, no unipotent radical, no reductivity of any kind is expressed.
It is renamed

```lean
GenericIdealRadicalityHypothesis   -- field: genericIdealRadicality
```

with the docstring stating explicitly:

> This is not generic-fibre reductivity.  It is only the radicality consequence
> used by the formalized layer.

The hypothesis records the last link of `reductive ⇒ smooth ⇒ reduced ⇒
defining ideal radical`.  It was previously not consumed anywhere; it now is,
by `GenericIdealRadicalityHypothesis.genericFibreSubgroup_isReduced` and
`VasiuAE3ActualSourceData.genericFibreSubgroup_isReduced`, so it is no longer a
decorative headline hypothesis.  It is also non-vacuous: radicality fails for
`μ_p` in characteristic `p`.

No `IsReductive : AffineGroupHopf K → Prop` was introduced in its place.  Actual
reductivity remains Target-O/M external mathematics.

Regressions: the build fails if `VasiuICM.GenericReductivityHypothesis`
reappears, if `genericReductivity` reappears as a field of the source package,
or if the radicality hypothesis stops being consumed.

## 7. Verification

* `lake build` of the whole library, plus explicit builds of
  `RequestProject.Concrete.AffineGroupBaseChange`,
  `RequestProject.Concrete.GenericFibreLocalization`,
  `RequestProject.Open.FlatSchematicClosureTarget`,
  `RequestProject.Conditional.AffineAmalgamatedGroup`,
  `RequestProject.Conditional.AE3GlobalReductiveClosure`,
  `RequestProject.Conditional.VasiuAE3ActualSourceData`,
  `RequestProject.Audit.TrivialAE3Model`.
* No `sorry`, `admit`, new `axiom`, `unsafe` or `implemented_by` in any of the
  migrated files.
* `#print axioms` on the closure endpoints reports only `propext`,
  `Classical.choice`, `Quot.sound`.
* Semantic gates: 0 errors, 0 warnings; no panic in `AUDIT/build.log`.

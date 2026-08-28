# Public AE.3 adapter migration report (step 3)

This report records the third step of the public AE.3 migration: the
*source-side adapter* package `VasiuICM.VasiuAE3ActualSourceData` and the
audit/census layer that describes it.

## What changed

### 1. `RequestProject/Conditional/VasiuAE3ActualSourceData.lean`

Before this round the source package carried

```text
LocalReductiveClosureGroup   : Index → Type u
localGroupCoordinateRing     : Index → Type u
localGroupCoordinateRing_eq  : ∀ i, LocalCoordinateAlgebra i = localGroupCoordinateRing i
```

i.e. a bare carrier type for the local reductive closure group, an unrelated
second type for "its coordinate ring", and a *type equality* tying the latter to
the diagram's local coordinate algebra.  Nothing forced the carrier to be a
group scheme, and nothing forced the coordinate ring to be its coordinate ring.

It now carries

```lean
LocalReductiveClosureGroup : Index → AffineGroupHopf.{u, u} R
localGroupCoordEquiv : ∀ i,
  LocalCoordinateAlgebra i ≃ₐ[R] (LocalReductiveClosureGroup i).Coord
```

so the local reductive closure group is an **actual affine group scheme of
finite type over `R`, represented by its coordinate Hopf algebra**, and the
source's local coordinate algebra is identified with that group's coordinate
algebra by an `R`-algebra equivalence rather than by an equality of unrelated
types.

### 2. Local-group agreement theorem

`VasiuAE3ActualStandardDescentTheorems` gained

```lean
localGroups_eq_source : ∀ i,
  (localData.LocalAffineGroup i).Coord ≃ₐc[D.R] (D.LocalReductiveClosureGroup i).Coord
```

a bialgebra equivalence expressing that the local affine groups of the abstract
amalgamation diagram agree with the source package's local reductive closure
groups.  Previously the two sides could not even be compared, since one of them
was a detached carrier type.

### 3. Witness model

`RequestProject/Audit/TrivialAE3Model.lean` supplies the trivial witness:
`LocalReductiveClosureGroup := fun _ => AffineGroupHopf.trivial Base`,
`localGroupCoordEquiv := fun _ => AlgEquiv.refl`, and
`localGroups_eq_source := fun _ => BialgEquiv.refl Base Base`.  The migrated
signatures therefore remain inhabited; no field was made vacuous or
unsatisfiable.

### 4. Regression guards

`RequestProject/Audit/GateTests.lean` gained structural guards checking, for all
three migrated packages (`LocalAffineGroupDescentData`,
`AffineGroupDescentEffectivity`, `VasiuAE3ActualSourceData`), that the removed
detached fields are absent and the new represented fields are present.  The file
now imports `RequestProject.Conditional.VasiuAE3ActualSourceData` directly, so
the guard always runs against a declaration that is genuinely in the
environment.

### 5. Census and registry

* `RequestProject/Audit/SourceTypeCensus.lean`:
  `LocalAffineGroupDescentData` → `TYPE_EXACT`,
  `AffineGroupDescentEffectivity` → `TYPE_EXACT`,
  `QuotientCoverDescentTheorems` → `TYPE_FAITHFUL_BLUEPRINT`;
  `VasiuAE3ActualSourceData` keeps `SOURCE_INDEXED_BUT_UNDER_TYPED` — its
  local-group field is now exact, but `GenericGroup`, `AmbientGL`, `AUTss` and
  `SchematicClosure` remain bare types/sets.
* `RequestProject/Audit/Registry.lean`: the G3 justification for
  `QuotientCoverDescentTheorems` was rewritten to describe the represented
  signatures.
* `GLOBAL_SOURCE_TYPE_CENSUS.md` §§9.2–9.4 and §10 were rewritten with explicit
  pre-/post-migration subsections.

## What deliberately did **not** change

* No endpoint statement was strengthened.  `amalgamatedGroup_eq_schematicClosure`,
  `ae3_corrected_reductiveClosure`, `vasiu_corrected_AE3_reductive_closure` and
  the Moonen Claim 5.9.2 chain have the same logical content as before.
* `SchematicClosure : Set AmbientGL` is untouched; retyping it onto
  `RequestProject/Open/FlatSchematicClosureTarget.lean` is the remaining AE.3
  fidelity item, and the genuinely open mathematics there (coideal descent,
  flatness, fibre reductivity) stays open and disclosed.
* `RequestProject/MinimalCore.lean` was not modified.

## Verification

* `lake build` — completed successfully (8317 jobs), no errors, no warnings.
* Semantic gates — `0 violations (error)`, `0 warnings`, `113 informational`,
  all gate expectations met.
* No `PANIC` / `loose bvar` occurrences in `AUDIT/build.log`.
* No `sorry` and no new `axiom` in any file touched by this round.

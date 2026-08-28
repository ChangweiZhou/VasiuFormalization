# Public AE.3 migration, step 1 — `LocalAffineGroupDescentData`

Scope of this round: **only** the first detached public AE.3 affine-group
carrier.  The descended group (`AffineGroupDescentEffectivity`) and the
set-level schematic closure (`AmalgamatedEmbeddingClosureData`) are deliberately
*not* migrated here.

## 1. Dependency list produced before editing

Declarations depending on the old local carrier
(`LocalAffineGroup : D.Index → Type uG`, `localGroup : ∀ i, Group _`,
`localCoordinateRing`, `localCoordinateRing_eq`):

| site | dependency |
| --- | --- |
| `RequestProject/Conditional/AffineAmalgamatedGroup.lean` | the structure itself and `attribute [instance] …localGroup` |
| `RequestProject/Conditional/AffineAmalgamatedGroup.lean` | `AffineGroupDescentEffectivity.localPullback : ∀ i, DescendedAffineGroup →* L.LocalAffineGroup i` |
| `RequestProject/Conditional/AffineAmalgamatedGroup.lean` | `QuotientCoverDescentTheorems.{IsSmoothAffineGroup, IsReductiveAffineGroup, localSmooth, localReductive, smooth_of_…, reductive_of_…}` |
| `RequestProject/Conditional/AffineAmalgamatedGroup.lean` | `descendedAffineGroup_smooth_reductive` |
| `RequestProject/Conditional/AE3GlobalReductiveClosure.lean` | `AE3CorrectedGlobalClosureData.localData_of_overlap`, `AE3CorrectedReductiveClosure`, `ae3_corrected_reductiveClosure` |
| `RequestProject/Conditional/VasiuAE3ActualSourceData.lean` | `VasiuAE3ActualStandardDescentTheorems.{localData, localGroups_eq_source}` |
| `RequestProject/Audit/TrivialAE3Model.lean` | `trivialLocalData`, `trivialDescentTheorems`, `trivialStandardDescent` |
| `RequestProject/Audit/SourceTypeCensus.lean`, `RequestProject/Audit/Registry.lean` | governance metadata |

## 2. Fields removed

From `VasiuICM.FiniteAffineAmalgamDiagram.LocalAffineGroupDescentData`:

```text
LocalAffineGroup     : D.Index → Type uG          (retyped, see below)
localGroup           : ∀ i, Group (LocalAffineGroup i)   -- removed
localCoordinateRing  : D.Index → Type uA                 -- removed
localCoordinateRing_eq : ∀ i, localCoordinateRing i = D.Local i  -- removed
```

together with `attribute [instance] LocalAffineGroupDescentData.localGroup`.

## 3. Fields added

```lean
LocalAffineGroup : D.Index → AffineGroupHopf.{uR, uA} D.R
localCoordEquiv  : ∀ i, D.Local i ≃ₐ[D.R] (LocalAffineGroup i).Coord
```

A local affine group is now *one* object: a commutative Hopf `D.R`-algebra of
finite type.  No abstract group can be chosen beside it.

Derived (not fields):

* `LocalAffineGroupDescentData.localPoints L i A = (L.LocalAffineGroup i).Points A`
  — the ordinary group of `A`-points, obtained from the Hopf structure by
  `AffineGroupHopf.Points`;
* `LocalAffineGroupDescentData.local_finiteType` — the diagram's local
  coordinate algebra `D.Local i` is of finite type over `D.R`.  This is a
  *theorem* now available only because the coordinate algebra of an
  `AffineGroupHopf` carries `Algebra.FiniteType`; the old
  `localCoordinateRing_eq` field could not express it.

## 4. Coordinate-algebra relationship

The ambient `FiniteAffineAmalgamDiagram` is typed at the **algebra** level:
`D.Local i` carries only `CommRing` and `Algebra D.R`, and `D.overlapSymm` is an
`AlgEquiv`.  There is therefore no coalgebra structure on the diagram side to
compare with, and a `BialgEquiv`/`BialgHom` identification is not typable.

Accordingly the relationship is an actual `D.R`-algebra equivalence

```lean
localCoordEquiv : ∀ i, D.Local i ≃ₐ[D.R] (LocalAffineGroup i).Coord
```

with the Hopf structure living on `LocalAffineGroup i` — the source of truth —
and transported to `D.Local i` along the equivalence.  This is the same
"forgetting" direction as the pilot's `AE3RepresentedAmalgamPilot.overlapAlgEquiv`,
which derives an `AlgEquiv` from a `BialgEquiv` in order to feed the public,
algebra-level diagram.  The Hopf structure is not irrelevant; it is simply
carried by the represented object rather than by the diagram.

Making the relationship definitional (`D.Local i = (LocalAffineGroup i).Coord`)
would require changing `FiniteAffineAmalgamDiagram` itself so that its local and
overlap algebras are coordinate Hopf algebras and `overlapSymm` is a
`BialgEquiv`, i.e. replacing the diagram by the pilot's
`AE3RepresentedAmalgamPilot`.  That is a diagram-level migration and is out of
scope for this round.

## 5. Overlap morphisms

Unchanged in this round, and correctly so: the overlap identifications
(`overlapSymm`, `overlapSymm_left`, `overlapSymm_right`, `cocycle`) are fields of
`FiniteAffineAmalgamDiagram`, not of the local descent datum, and the pilot
`RequestProject/Conditional/AE3AffineGroupHopfPilot.lean` already carries the
corrected `overlapSymm : … ≃ₐc[R] …` (a `BialgEquiv`) together with the derived
`overlapAlgEquiv` used to build a public diagram.  Migrating the public
diagram's own overlap type is part of the diagram-level migration described
above.

## 6. Direct dependents repaired (minimal set)

* `AffineGroupDescentEffectivity.localPullback` now has type
  `∀ i, DescendedAffineGroup →* (L.LocalAffineGroup i).Points D.R`: the plain
  group on the right is *derived* from the represented local group, not a new
  abstract-group datum.
* `QuotientCoverDescentTheorems`: `IsSmoothAffineGroup` and
  `IsReductiveAffineGroup` are retyped to
  `AffineGroupHopf.{uR, uA} D.R → Prop`, so the local hypotheses
  `localSmooth`/`localReductive` are now statements about actual affine groups.
* `AE3GlobalReductiveClosure.lean`, `VasiuAE3ActualSourceData.lean`,
  `TrivialAE3Model.lean`: adapted to the new field names and types.
  `VasiuAE3ActualStandardDescentTheorems.localGroups_eq_source` changed from an
  equality of two bare types to
  `D.LocalReductiveClosureGroup i ≃ (localData.LocalAffineGroup i).Points …`,
  i.e. the source's local group is now identified with the points of an actual
  affine group scheme.

## 7. What remains old-style

* `AffineGroupDescentEffectivity.DescendedAffineGroup : Type uG` with a separate
  `descendedGroup : Group _` and a `coordinateRing : Subring (∀ i, D.Local i)`
  that is not asserted to represent it — **step 2**.
* `QuotientCoverDescentTheorems.IsSmoothDescendedGroup`,
  `IsReductiveDescendedGroup : Type uG → Prop` — bare-type predicates that exist
  *only* because the descended group is not yet represented.  They are new field
  names, not new mathematics: they are the descended half of the two old
  predicates, split off so that the local half could be typed correctly now.
  They are removed in step 2.
* `AmalgamatedEmbeddingClosureData.SchematicClosure : Set AmbientGL` — step 4.
* The public `FiniteAffineAmalgamDiagram` is still an algebra-level diagram.

## 8. Regression guard

`RequestProject/Audit/GateTests.lean` (cluster-5 guard) now additionally fails
the build if

* `localGroup`, `localCoordinateRing` or `localCoordinateRing_eq` reappears as a
  field of `VasiuICM.FiniteAffineAmalgamDiagram.LocalAffineGroupDescentData`;
* `LocalAffineGroupDescentData.LocalAffineGroup` stops being valued in
  `VasiuICM.AffineGroupHopf`;
* `localCoordEquiv`, `localPoints` or `local_finiteType` disappears.

## 9. Verification

```text
lake build RequestProject.Conditional.AffineAmalgamatedGroup   -- green
lake build RequestProject.Audit.TrivialAE3Model                -- green
bash ./scripts/run_semantic_gates.sh                           -- 0 errors, 0 warnings
                                                               -- 30 gate expectations met
                                                               -- no Lean metaprogram panic
lake build                                                     -- 8317 jobs, success
```

No `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by` was introduced;
`AUDIT/source_scan.txt` is unchanged apart from regenerated timestamps.

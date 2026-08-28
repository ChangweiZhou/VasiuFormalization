# Public AE.3 migration, step 2 — `AffineGroupDescentEffectivity`

Scope: **only** the descended affine group of the public corrected-AE.3 descent
layer.  The set-level schematic closure
(`AmalgamatedEmbeddingClosureData.SchematicClosure : Set AmbientGL`) is *not*
retyped here; it is left isolated for the next step.  No endpoint statement was
strengthened.

## 1. The descended package before the migration

```lean
DescendedAffineGroup : Type uG
descendedGroup : Group DescendedAffineGroup
coordinateRing : Subring (∀ i, D.Local i) := D.globalCoordinateAlgebra
coordinateRing_eq : coordinateRing = D.globalCoordinateAlgebra
localPullback : ∀ i, DescendedAffineGroup →* (L.LocalAffineGroup i).Points D.R
```

Redundant or defective once the descended object is an `AffineGroupHopf`:

| field | verdict |
| --- | --- |
| `DescendedAffineGroup : Type uG` | retyped to a represented object |
| `descendedGroup : Group _` | removed — the group law is the Hopf structure |
| `coordinateRing` | removed — the coordinate algebra is the object's own datum |
| `coordinateRing_eq` | removed — replaced by an actual algebra equivalence with the equalizer |
| `localPullback` | retyped to a morphism of affine groups |

## 2. The descended group is now represented

New supporting declarations on the diagram itself:

* `FiniteAffineAmalgamDiagram.globalCoordinateSubalgebra : Subalgebra D.R (∀ i, D.Local i)`
  — the `Subalgebra` refinement of the existing `globalCoordinateAlgebra`
  subring, with `coe_globalCoordinateSubalgebra` proving they have the same
  elements;
* `FiniteAffineAmalgamDiagram.Equalizer := ↥globalCoordinateSubalgebra`;
* `FiniteAffineAmalgamDiagram.equalizerEval i : D.Equalizer →ₐ[D.R] D.Local i`,
  with `equalizerEval_apply`.

New shape of the structure:

```lean
DescendedAffineGroup : AffineGroupHopf D.R
coordinateEquiv : D.Equalizer ≃ₐ[D.R] DescendedAffineGroup.Coord
localPullback : ∀ i, AffineGroupHopf.Hom (L.LocalAffineGroup i) DescendedAffineGroup
localPullback_coord : ∀ i a,
  localPullback i (coordinateEquiv a) = L.localCoordEquiv i (D.equalizerEval i a)
```

Definitional equality `DescendedAffineGroup.Coord = D.Equalizer` is not
available, because the caller supplies the affine group; the identification is
therefore an actual `D.R`-algebra equivalence, which is the strongest
identification typable here: the equalizer carries no coalgebra structure of its
own — supplying one is exactly the missing descent theorem — so a `BialgEquiv`
is not statable in this direction.

## 3. The genuinely missing descent theorem stays explicit and typed

The pilot (`RequestProject/Conditional/AE3AffineGroupHopfPilot.lean`) identified
the two nonformal consequences precisely:

* the equalizer needs a compatible comultiplication (a `HopfAlgebra` structure);
* finite type of the equalizer must be proved.

Both are now *inside* the represented object: to inhabit
`AffineGroupDescentEffectivity` a caller must exhibit an `AffineGroupHopf D.R`
whose coordinate algebra is the equalizer, and an `AffineGroupHopf` carries a
genuine `HopfAlgebra` instance and a genuine `Algebra.FiniteType` proof.  They
are therefore typed statements about the actual equalizer, not detached
semantic fields.  In particular **no**

```text
IsRepresentable : Prop      IsAffine : Prop      IsFiniteType : Prop
```

field was introduced; a regression guard fails the build if one appears.

The consequence `descended_finiteType : Algebra.FiniteType D.R D.Equalizer` is
now a theorem.

## 4. Pullbacks are affine-group morphisms

`localPullback i : AffineGroupHopf.Hom (L.LocalAffineGroup i) DescendedAffineGroup`,
i.e. contravariantly a bialgebra map `O(G) → O(G_i)` — the correct direction:
the local charts map *into* the amalgamated group, so coordinate functions
restrict from the global object to the chart.  `localPullback_coord` pins the
underlying algebra map to the actual evaluation `D.equalizerEval i` of a
compatible family, read through `coordinateEquiv` and `localCoordEquiv`, so the
pullbacks are not free-floating maps.

Maps on points are derived, not assumed:

```lean
AffineGroupDescentEffectivity.localPointsMap E i A :
  L.localPoints i A →* E.descendedPoints A
```

built from `AffineGroupHopf.Hom.pointsMap`.

## 5. Endpoint statements preserved

`AE3CorrectedReductiveClosure`, `ae3_corrected_reductiveClosure`,
`vasiu_corrected_AE3_reductive_closure` and the Moonen Claim 5.9.2 chain are
unchanged in content.  The only edits were mechanical: the two smoothness /
reductivity predicates of `QuotientCoverDescentTheorems` are now applied to the
represented descended group, so the temporary step-1 fields
`IsSmoothDescendedGroup` / `IsReductiveDescendedGroup` are **gone** and the
original field names `IsSmoothAffineGroup` / `IsReductiveAffineGroup` carry the
whole statement again.

`AmalgamatedEmbeddingClosureData` was repaired only enough to compile: its
`embedding` and `genericFibre` now start from `E.descendedPoints D.R` instead of
a bare type.  `SchematicClosure : Set AmbientGL` is untouched, and the
closure-equality endpoint is unchanged.

## 6. Regression guard

`RequestProject/Audit/GateTests.lean` now fails the build if

* `descendedGroup`, `coordinateRing` or `coordinateRing_eq` reappears as a field
  of `AffineGroupDescentEffectivity`;
* `IsRepresentable`, `IsAffine` or `IsFiniteType` appears as a field of it;
* `DescendedAffineGroup` stops being valued in `VasiuICM.AffineGroupHopf`;
* any of `Equalizer`, `equalizerEval`, `coordinateEquiv`, `localPullback_coord`,
  `descendedPoints`, `localPointsMap`, `descended_finiteType` disappears.

## 7. Verification

```text
lake build RequestProject.Conditional.AffineAmalgamatedGroup   -- green
lake build RequestProject.Audit.TrivialAE3Model                -- green
bash ./scripts/run_semantic_gates.sh                           -- 0 errors, 0 warnings
                                                               -- 30 gate expectations met
                                                               -- no Lean metaprogram panic
lake build                                                     -- 8317 jobs, success
```

The Gate G1 trivial model was rebuilt against the new carriers: the descended
object of the one-chart trivial cover is `AffineGroupHopf.trivial Base`, and
`trivialEqualizerEquiv` is an actual algebra equivalence between the diagram's
compatible-family equalizer and the base field, so the trivial-model certificate
is still a real inhabitant and not a stub.

No `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by` was introduced.

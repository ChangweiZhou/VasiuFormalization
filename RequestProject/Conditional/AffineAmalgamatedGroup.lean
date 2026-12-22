import RequestProject.Open.FlatSchematicClosureTarget
import RequestProject.Concrete.AffineGroupProperties

/-!
# Finite affine amalgamation and the exact affine-group effectivity boundary

The compatible-family coordinate algebra is constructed internally.  This file
does not pretend to construct Hopf operations by returning types.  Instead it
states the standard affine-group descent/effectivity theorem as one exact
interface indexed by the actual equalizer algebra, its `R`-algebra structure,
the local affine groups, and their overlap isomorphisms.

The final `AmalgamatedEmbeddingClosureData` section is a separate
integral-domain fraction-field auxiliary modelling Vasiu §4.3.7(3).  It is not
part of the reduced-base corrected-AE.3 §4.3.6 source package.  The underlying
amalgamation/effectivity machinery above it requires no domain hypothesis.
-/

namespace VasiuICM

universe uR uI uA uO uG uGD

/-- A finite diagram of commutative `R`-algebras with actual restriction maps,
pairwise overlap symmetries, and a triple-overlap cocycle.  This is the
coordinate-ring (contravariant) form of the quotient-cover diagram. -/
structure FiniteAffineAmalgamDiagram where
  R : Type uR
  commRingR : CommRing R
  Index : Type uI
  indexFintype : Fintype Index
  indexDecidableEq : DecidableEq Index
  Local : Index → Type uA
  localCommRing : ∀ i, CommRing (Local i)
  localAlgebra : ∀ i, Algebra R (Local i)
  Overlap : Index → Index → Type uO
  overlapCommRing : ∀ i j, CommRing (Overlap i j)
  overlapAlgebra : ∀ i j, Algebra R (Overlap i j)
  restrictLeft : ∀ i j, Local i →ₐ[R] Overlap i j
  restrictRight : ∀ i j, Local j →ₐ[R] Overlap i j
  overlapSymm : ∀ i j, Overlap i j ≃ₐ[R] Overlap j i
  overlapSymm_left : ∀ i j a,
    overlapSymm i j (restrictLeft i j a) = restrictRight j i a
  overlapSymm_right : ∀ i j a,
    overlapSymm i j (restrictRight i j a) = restrictLeft j i a
  TripleOverlap : Index → Index → Index → Type uO
  tripleCommRing : ∀ i j k, CommRing (TripleOverlap i j k)
  tripleAlgebra : ∀ i j k, Algebra R (TripleOverlap i j k)
  overlapToTripleLeft : ∀ i j k, Overlap i j →ₐ[R] TripleOverlap i j k
  overlapToTripleRight : ∀ i j k, Overlap i k →ₐ[R] TripleOverlap i j k
  cocycle : ∀ i j k a,
    overlapToTripleLeft i j k (restrictLeft i j a) =
      overlapToTripleRight i j k (restrictLeft i k a)

attribute [instance] FiniteAffineAmalgamDiagram.commRingR
attribute [instance] FiniteAffineAmalgamDiagram.indexFintype
attribute [instance] FiniteAffineAmalgamDiagram.indexDecidableEq
attribute [instance] FiniteAffineAmalgamDiagram.localCommRing
attribute [instance] FiniteAffineAmalgamDiagram.localAlgebra
attribute [instance] FiniteAffineAmalgamDiagram.overlapCommRing
attribute [instance] FiniteAffineAmalgamDiagram.overlapAlgebra
attribute [instance] FiniteAffineAmalgamDiagram.tripleCommRing
attribute [instance] FiniteAffineAmalgamDiagram.tripleAlgebra

namespace FiniteAffineAmalgamDiagram

/-- Compatible local coordinate functions. -/
def Compatible (D : FiniteAffineAmalgamDiagram) : Set (∀ i, D.Local i) :=
  {a | ∀ i j, D.restrictLeft i j (a i) = D.restrictRight i j (a j)}

/-- **The global coordinate algebra**, internally constructed as the equalizer
subring of compatible local coordinate functions. -/
def globalCoordinateAlgebra (D : FiniteAffineAmalgamDiagram) :
    Subring (∀ i, D.Local i) where
  carrier := D.Compatible
  zero_mem' := by intro i j; simp
  one_mem' := by intro i j; simp
  add_mem' := by
    intro a b ha hb i j
    change D.restrictLeft i j (a i + b i) = D.restrictRight i j (a j + b j)
    rw [map_add, map_add, ha i j, hb i j]
  mul_mem' := by
    intro a b ha hb i j
    change D.restrictLeft i j (a i * b i) = D.restrictRight i j (a j * b j)
    rw [map_mul, map_mul, ha i j, hb i j]
  neg_mem' := by
    intro a ha i j
    change D.restrictLeft i j (-a i) = D.restrictRight i j (-a j)
    rw [map_neg, map_neg, ha i j]

/-- Projection from the equalizer to an actual local coordinate algebra. -/
def projection (D : FiniteAffineAmalgamDiagram) (i : D.Index) :
    D.globalCoordinateAlgebra →+* D.Local i where
  toFun := fun a => a.1 i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The internally constructed equalizer has the expected extensionality. -/
theorem globalCoordinateAlgebra_ext (D : FiniteAffineAmalgamDiagram)
    {a b : D.globalCoordinateAlgebra}
    (h : ∀ i, D.projection i a = D.projection i b) : a = b := by
  apply Subtype.ext
  funext i
  exact h i

/-- **The compatible-family equalizer as an actual `D.R`-subalgebra** of the
product of the local coordinate algebras.  It has exactly the same elements as
`globalCoordinateAlgebra`; the refinement is that the algebra structure over the
base is recorded, which is what the descended affine group's coordinate algebra
needs. -/
def globalCoordinateSubalgebra (D : FiniteAffineAmalgamDiagram) :
    Subalgebra D.R (∀ i, D.Local i) where
  carrier := D.Compatible
  zero_mem' := by intro i j; simp
  one_mem' := by intro i j; simp
  add_mem' := by
    intro a b ha hb i j
    change D.restrictLeft i j (a i + b i) = D.restrictRight i j (a j + b j)
    rw [map_add, map_add, ha i j, hb i j]
  mul_mem' := by
    intro a b ha hb i j
    change D.restrictLeft i j (a i * b i) = D.restrictRight i j (a j * b j)
    rw [map_mul, map_mul, ha i j, hb i j]
  algebraMap_mem' := by
    intro r i j
    change D.restrictLeft i j (algebraMap D.R _ r) = D.restrictRight i j (algebraMap D.R _ r)
    rw [AlgHomClass.commutes, AlgHomClass.commutes]

/-- The subalgebra refinement really refines the existing equalizer subring:
they have the same underlying set. -/
theorem coe_globalCoordinateSubalgebra (D : FiniteAffineAmalgamDiagram) :
    (D.globalCoordinateSubalgebra : Set (∀ i, D.Local i))
      = (D.globalCoordinateAlgebra : Set (∀ i, D.Local i)) := rfl

/-- **The compatible-family equalizer, as a type.**  This is the coordinate
algebra of the descended affine group. -/
abbrev Equalizer (D : FiniteAffineAmalgamDiagram) :=
  ↥D.globalCoordinateSubalgebra

/-- Evaluation of a compatible family at the chart `i`, as an actual algebra
homomorphism.  Contravariantly this is the restriction of a global coordinate
function to the chart. -/
def equalizerEval (D : FiniteAffineAmalgamDiagram) (i : D.Index) :
    D.Equalizer →ₐ[D.R] D.Local i :=
  (Pi.evalAlgHom D.R (fun i => D.Local i) i).comp D.globalCoordinateSubalgebra.val

@[simp]
theorem equalizerEval_apply (D : FiniteAffineAmalgamDiagram) (i : D.Index) (a : D.Equalizer) :
    D.equalizerEval i a = a.1 i := rfl

/-- Actual local affine-group objects supplied by the corrected AE.3 case
analysis, each an **actual affine group scheme of finite type** over the base
ring of the diagram, represented by its coordinate Hopf algebra.

**Public AE.3 migration, step 1.**  The former triple

```text
LocalAffineGroup : D.Index → Type uG
localGroup : ∀ i, Group (LocalAffineGroup i)
localCoordinateRing : D.Index → Type uA
localCoordinateRing_eq : ∀ i, localCoordinateRing i = D.Local i
```

was an abstract group placed beside a coordinate ring with *nothing relating
them* (`GLOBAL_SOURCE_TYPE_CENSUS.md` §9).  It is replaced by the single field
`LocalAffineGroup : D.Index → AffineGroupHopf D.R`: there is only one object per
chart, so an abstract group can no longer be chosen independently of a
coordinate algebra, and the ordinary group of points is *derived* as
`(LocalAffineGroup i).Points A` (`localPoints` below), never chosen.

The diagram `D` is typed at the *algebra* level — `D.Local i` carries only a
`CommRing` and an `Algebra D.R`, and `D.overlapSymm` is an `AlgEquiv` — so the
identification of the diagram's local coordinate algebra with the coordinate
algebra of the local affine group cannot be a bialgebra equivalence: the
diagram side has no coalgebra structure to compare with.  The Hopf structure
lives on `LocalAffineGroup i`, which is the source of truth, and
`localCoordEquiv` transports it to `D.Local i`.  See
`PUBLIC_AE3_LOCAL_GROUP_MIGRATION_REPORT.md`.

The overlap identifications and the triple cocycle are deliberately **not**
fields: they are already theorems of the diagram itself
(`FiniteAffineAmalgamDiagram.overlapSymm_left`, `overlapSymm_right` and
`cocycle`), so recording them here again as caller-selected propositions paired
with their own witnesses would add no content. -/
structure LocalAffineGroupDescentData (D : FiniteAffineAmalgamDiagram) where
  /-- The local affine group at the chart `i`: one actual finite-type affine
  group over `D.R`, given by its coordinate Hopf algebra.

  The coordinate universe is left free rather than being tied to `D.Local i`'s:
  the local and descended affine groups must live in a common `AffineGroupHopf`
  universe, because `AffineGroupHopf.Hom` is universe-homogeneous, whereas the
  descended coordinate algebra is the equalizer inside `∀ i, D.Local i`.  The
  identification with `D.Local i` is `localCoordEquiv`, which is heterogeneous. -/
  LocalAffineGroup : D.Index → AffineGroupHopf.{_, uG} D.R
  /-- The diagram's local coordinate algebra **is** the coordinate algebra of
  the local affine group, via an actual `D.R`-algebra equivalence. -/
  localCoordEquiv : ∀ i : D.Index, D.Local i ≃ₐ[D.R] (LocalAffineGroup i).Coord

namespace LocalAffineGroupDescentData

variable {D : FiniteAffineAmalgamDiagram}

/-- **The ordinary group of `A`-points of the local affine group at `i`.**
This is how a downstream consumer obtains a plain group: it is derived from the
coordinate Hopf algebra by `AffineGroupHopf.Points`, and is not an independent
datum of the descent package. -/
noncomputable abbrev localPoints (L : LocalAffineGroupDescentData D) (i : D.Index)
    (A : Type*) [CommRing A] [Algebra D.R A] :=
  (L.LocalAffineGroup i).Points A

/-- The local coordinate algebra of the diagram is of finite type over the
base, because it is the coordinate algebra of a finite-type affine group.  This
is content the old `localCoordinateRing_eq` field could not express. -/
theorem local_finiteType (L : LocalAffineGroupDescentData D) (i : D.Index) :
    Algebra.FiniteType D.R (D.Local i) :=
  Algebra.FiniteType.equiv (L.LocalAffineGroup i).finiteTypeCoord (L.localCoordEquiv i).symm

end LocalAffineGroupDescentData

/-- **External standard affine-group descent/effectivity theorem.**

**Public AE.3 migration, step 2.**  The former detached pair

```text
DescendedAffineGroup : Type uG
descendedGroup : Group DescendedAffineGroup
coordinateRing : Subring (∀ i, D.Local i)
coordinateRing_eq : coordinateRing = D.globalCoordinateAlgebra
```

said that the caller has *some* abstract group and, separately, that a chosen
subring is the equalizer, with nothing asserting that the one is represented by
the other (`GLOBAL_SOURCE_TYPE_CENSUS.md` §9.3).  It is replaced by a single
represented object `DescendedAffineGroup : AffineGroupHopf D.R` together with an
actual `D.R`-algebra equivalence `coordinateEquiv` identifying its coordinate
algebra with the compatible-family equalizer `D.Equalizer`.

Effectivity of the descent is exactly the existence of such an object: the
genuinely nonformal content is that the equalizer carries a compatible Hopf
structure (a comultiplication descending to `E ⊗ E`) and is of finite type over
`D.R`.  Both are now *inside* the represented object rather than being detached
`IsRepresentable` / `IsAffine` / `IsFiniteType` propositions: an
`AffineGroupHopf` cannot be built without them.

The local pullbacks are morphisms of affine groups `G_i → G`, i.e.
contravariantly bialgebra maps `O(G) → O(G_i)`, and `localPullback_coord` pins
their underlying algebra map down to the actual evaluation of a compatible
family at the chart `i`.  They are therefore not free-floating maps. -/
structure AffineGroupDescentEffectivity (D : FiniteAffineAmalgamDiagram)
    (L : LocalAffineGroupDescentData.{uG} D) where
  /-- The descended object: one actual finite-type affine group over `D.R`. -/
  -- Lean 4.31: named universe, independent of the local groups' (`Hom` is heterogeneous).
  DescendedAffineGroup : AffineGroupHopf.{_, uGD} D.R
  /-- Its coordinate algebra **is** the compatible-family equalizer of the
  diagram, as a `D.R`-algebra. -/
  coordinateEquiv : D.Equalizer ≃ₐ[D.R] DescendedAffineGroup.Coord
  /-- The local pullback at the chart `i`: a morphism of affine groups
  `G_i → G`, represented by the bialgebra map `O(G) → O(G_i)`. -/
  localPullback : ∀ i, AffineGroupHopf.Hom (L.LocalAffineGroup i) DescendedAffineGroup
  /-- The pullback really is restriction of coordinate functions to the chart:
  its underlying algebra map is the evaluation of the equalizer at `i`, read
  through the two coordinate identifications. -/
  localPullback_coord : ∀ (i : D.Index) (a : D.Equalizer),
    localPullback i (coordinateEquiv a) = L.localCoordEquiv i (D.equalizerEval i a)

namespace AffineGroupDescentEffectivity

variable {D : FiniteAffineAmalgamDiagram} {L : LocalAffineGroupDescentData D}

/-- **The ordinary group of `A`-points of the descended affine group.**  Derived
from the coordinate Hopf algebra; there is no independent `Group` datum to
choose. -/
noncomputable abbrev descendedPoints (E : AffineGroupDescentEffectivity D L)
    (A : Type*) [CommRing A] [Algebra D.R A] :=
  E.DescendedAffineGroup.Points A

/-- The map on points induced by the local pullback: a point of the local affine
group at the chart `i` gives a point of the descended group.  This replaces the
old abstract `localPullback` field with a *derived* group homomorphism. -/
noncomputable def localPointsMap (E : AffineGroupDescentEffectivity D L) (i : D.Index)
    (A : Type*) [CommRing A] [Algebra D.R A] :
    L.localPoints i A →* E.descendedPoints A :=
  AffineGroupHopf.Hom.pointsMap (A := A) (E.localPullback i)

/-- The descended coordinate algebra is of finite type over the base.  With the
old detached `coordinateRing` field this was not even statable. -/
theorem descended_finiteType (E : AffineGroupDescentEffectivity D L) :
    Algebra.FiniteType D.R D.Equalizer :=
  Algebra.FiniteType.equiv E.DescendedAffineGroup.finiteTypeCoord E.coordinateEquiv.symm

end AffineGroupDescentEffectivity

/-- Smoothness and reductivity descent, stated as exact standard theorems about
the actual descended affine group rather than detached global propositions. -/
structure QuotientCoverDescentTheorems (D : FiniteAffineAmalgamDiagram)
    (L : LocalAffineGroupDescentData D) (E : AffineGroupDescentEffectivity D L) where
  /-- Reductivity of an affine group, likewise indexed by the represented
  object. -/
  IsReductiveAffineGroup : AffineGroupHopf D.R → Prop
  /-- Local smoothness is the actual `Algebra.Smooth` property of each
  represented coordinate algebra, not a caller-selected predicate. -/
  localSmooth : ∀ i, (L.LocalAffineGroup i).IsSmooth
  localReductive : ∀ i, IsReductiveAffineGroup (L.LocalAffineGroup i)
  smooth_of_effective_quotient_descent :
    (∀ i, (L.LocalAffineGroup i).IsSmooth) →
      E.DescendedAffineGroup.IsSmooth
  reductive_of_effective_quotient_descent :
    (∀ i, IsReductiveAffineGroup (L.LocalAffineGroup i)) →
      IsReductiveAffineGroup E.DescendedAffineGroup

/-- The exact smooth and reductive conclusions for the effectivized group. -/
theorem descendedAffineGroup_smooth_reductive
    (D : FiniteAffineAmalgamDiagram) (L : LocalAffineGroupDescentData D)
    (E : AffineGroupDescentEffectivity D L)
    (S : QuotientCoverDescentTheorems D L E) :
    E.DescendedAffineGroup.IsSmooth ∧
      S.IsReductiveAffineGroup E.DescendedAffineGroup :=
  ⟨S.smooth_of_effective_quotient_descent S.localSmooth,
    S.reductive_of_effective_quotient_descent S.localReductive⟩

/-- **Embedding and closure data tied to the actual effectivized affine group.**

**Public AE.3 migration, step 4.**  The former block

```text
AmbientGL : Type uA
embedding : E.descendedPoints D.R → AmbientGL
GenericGroup : Type uA
genericFibre : E.descendedPoints D.R → GenericGroup
originalGenericGroup : Set GenericGroup
genericFibre_eq_original : Set.range genericFibre = originalGenericGroup
SchematicClosure : Set AmbientGL
groupImage : Set AmbientGL := Set.range embedding
closureMinimality : SchematicClosure ⊆ groupImage
flatGenericDensity : groupImage ⊆ SchematicClosure
```

was entirely set-theoretic: the ambient `GL` was a bare type, the schematic
closure a bare subset of it with no scheme structure whatever, and "the group is
its closure" was the mutual inclusion of two chosen subsets — an equality the
caller could arrange by choosing the same subset twice.

It is replaced by the typed closure architecture of
`RequestProject/Open/FlatSchematicClosureTarget.lean`:

* `ambient` is an **actual affine group** over `D.R`;
* the amalgamated group is realised as an **actual closed subgroup** of it, i.e.
  by a Hopf ideal `descendedIdeal` of `O(ambient)` whose quotient algebra is
  identified with the coordinate algebra of `E.DescendedAffineGroup`;
* the generic fibre is the **constructed** base change `ambient ×_{D.R} K`, and
  `genericIdeal` is an actual Hopf ideal of its coordinate algebra;
* `genericFibre_eq_original` says that the extension of `descendedIdeal` to the
  generic fibre **is** the prescribed generic-fibre subgroup — the honest
  replacement of `Set.range genericFibre = originalGenericGroup`.

With flatness of the amalgamated group over the base (`descendedFlat`, which
is Vasiu §4.3.7(3)'s separate flatness requirement, here an input rather than a
silent assumption), the schematic closure itself is no longer a datum: it is
the contracted ideal `O(ambient) ∩ genericIdeal` of
`GenericFibreSubgroupData.contractedIdeal`, and the statement that the
amalgamated group *is* that closure is a **theorem**
(`amalgamatedGroup_eq_schematicClosure`) rather than a pair of caller-supplied
inclusions.  See `PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`. -/
/- **General §4.3.7(3) auxiliary.**  This augments an effectivized affine
amalgamation over an integral base by fraction-field generic-fibre and flat
closure data.  Prompt-4 deconflation preserves it as genuine general
mathematics but removes it from `VasiuAE3ActualSourceData`; the remaining split
from the legacy global endpoint is tracked for Prompt 8. -/
structure AmalgamatedEmbeddingClosureData (D : FiniteAffineAmalgamDiagram)
    (L : LocalAffineGroupDescentData D) (E : AffineGroupDescentEffectivity D L) where
  /-- The base of the amalgamation is an integral domain: needed for the generic
  fibre to exist at all. -/
  [domainR : IsDomain D.R]
  /-- The base is noetherian, as in Vasiu §4.3.6–4.3.7. -/
  [noetherianR : IsNoetherianRing D.R]
  /-- The fraction field of the base, over which the generic fibre lives. -/
  K : Type uR
  [fieldK : Field K]
  [algebraRK : Algebra D.R K]
  [fractionRingRK : IsFractionRing D.R K]
  /-- The ambient affine group (`GL` in the source), an actual affine group
  scheme of finite type over `D.R`, not a bare type. -/
  ambient : AffineGroupHopf.{uR, uG} D.R
  /-- The amalgamated group as an **actual closed subgroup** of the ambient
  group: the Hopf ideal of `O(ambient)` cutting it out. -/
  descendedIdeal : HopfIdeal D.R ambient.Coord
  /-- That closed subgroup **is** the descended affine group of the amalgamation,
  *as an affine group*: an isomorphism `≃ₐc[D.R]` of the coordinate **Hopf**
  algebras (a `BialgEquiv`).  This is the typed form of the old bare
  `embedding`.

  It is deliberately not a bare `AlgEquiv`: an algebra equivalence of the two
  coordinate algebras identifies only the underlying affine *schemes* and may
  fail to intertwine the comultiplications and counits, so it would not say
  that the closed subgroup cut out by `descendedIdeal` *is* the descended
  affine group.  Compatibility with the antipodes is then automatic, an antipode
  being determined by the bialgebra structure.  Where an algebra-level
  equivalence is needed it is *derived*, as `descendedCoordAlgEquiv`. -/
  descendedCoordEquiv :
    (ambient.Coord ⧸ descendedIdeal.toIdeal) ≃ₐc[D.R] E.DescendedAffineGroup.Coord
  /-- **Flatness of the amalgamated group over the base.**  Vasiu §4.3.7(3)
  insists this is a separate requirement; it is recorded here as an explicit
  input of the closure statement rather than being assumed silently. -/
  [descendedFlat : Module.Flat D.R (ambient.Coord ⧸ descendedIdeal.toIdeal)]
  /-- The prescribed generic-fibre subgroup, as an actual Hopf ideal of the
  coordinate algebra of the *constructed* generic fibre `ambient ×_{D.R} K`. -/
  genericIdeal : HopfIdeal K (ambient.genericFibre K).Coord
  /-- **The amalgamated group has the prescribed generic fibre.**  Replaces
  `Set.range genericFibre = originalGenericGroup`. -/
  genericFibre_eq_original :
    Ideal.map (ambient.toGenericFibre K) descendedIdeal.toIdeal = genericIdeal.toIdeal

namespace AmalgamatedEmbeddingClosureData

variable {D : FiniteAffineAmalgamDiagram} {L : LocalAffineGroupDescentData D}
  {E : AffineGroupDescentEffectivity D L}

/-- **The underlying `D.R`-algebra equivalence** of the affine-group
identification `descendedCoordEquiv`.  It is derived from the bialgebra
equivalence, never chosen independently of it; the quotient/minimality lemmas
below that only need the algebra structure use this. -/
noncomputable abbrev descendedCoordAlgEquiv (C : AmalgamatedEmbeddingClosureData D L E) :
    (C.ambient.Coord ⧸ C.descendedIdeal.toIdeal) ≃ₐ[D.R] E.DescendedAffineGroup.Coord :=
  C.descendedCoordEquiv.toAlgEquiv

/-- **The closure input of the amalgamation**, i.e. the amalgamation data read
as a `GenericFibreSubgroupData`: base, fraction field, ambient affine group and
generic-fibre Hopf ideal.  Everything the closure layer needs is already part of
the embedding data; nothing new is chosen here. -/
noncomputable abbrev closureInput (C : AmalgamatedEmbeddingClosureData D L E) :
    GenericFibreSubgroupData.{uR, uG} where
  R := D.R
  commRingR := D.commRingR
  domainR := C.domainR
  noetherianR := C.noetherianR
  K := C.K
  fieldK := C.fieldK
  algebraRK := C.algebraRK
  fractionRingRK := C.fractionRingRK
  ambient := C.ambient
  genericIdeal := C.genericIdeal

/-- **The represented effectivized affine group equals its schematic closure.**

The endpoint of the closure layer.  Its content is unchanged — "the amalgamated
group is the schematic closure of its generic fibre" — but it is now an equality
of an actual Hopf ideal of the ambient coordinate algebra with the actual
contracted ideal `O(ambient) ∩ J`, and it is *proved* from flatness plus the
generic-fibre identity by `GenericFibreSubgroupData.eq_contractedIdeal_of_flat`,
whereas before it was the antisymmetry of two caller-supplied set inclusions. -/
theorem amalgamatedGroup_eq_schematicClosure
    (C : AmalgamatedEmbeddingClosureData D L E) :
    C.descendedIdeal.toIdeal = C.closureInput.contractedIdeal := by
  haveI : Module.Flat C.closureInput.R
      (C.closureInput.ambient.Coord ⧸ C.descendedIdeal.toIdeal) := C.descendedFlat
  exact C.closureInput.eq_contractedIdeal_of_flat C.descendedIdeal.toIdeal
    C.genericFibre_eq_original

/-- **Coideal descent is not an extra hypothesis here.**  Because the
amalgamated group is already a closed subgroup, the contracted ideal is a Hopf
ideal: the layer-1 open condition of
`RequestProject/Open/FlatSchematicClosureTarget.lean` is *discharged* by the
amalgamation data. -/
theorem contractedClosure (C : AmalgamatedEmbeddingClosureData D L E) :
    ContractedClosureData C.closureInput where
  closure_comul_stable := by
    intro a ha
    rw [← C.amalgamatedGroup_eq_schematicClosure] at ha ⊢
    exact C.descendedIdeal.comul_mem a ha

/-- **The schematic closure of the amalgamated group's generic fibre is flat.**
Layer 2 of the closure architecture, again discharged by the amalgamation data:
the closure coincides with the amalgamated group, which is flat by
`descendedFlat`. -/
theorem flatClosure (C : AmalgamatedEmbeddingClosureData D L E) :
    FlatClosureGroupData C.closureInput where
  toContractedClosureData := C.contractedClosure
  closure_flat := by
    have h := C.amalgamatedGroup_eq_schematicClosure
    show Module.Flat D.R (C.ambient.Coord ⧸ C.closureInput.contractedIdeal)
    rw [← h]
    exact C.descendedFlat

/-- **The schematic closure as an actual affine group over the base**, with
coordinate algebra `O(ambient)/(O(ambient) ∩ J)`.  This is the object that the
old `SchematicClosure : Set AmbientGL` was standing in for. -/
noncomputable def schematicClosureGroup (C : AmalgamatedEmbeddingClosureData D L E) :
    AffineGroupHopf.{uR, uG} D.R :=
  C.contractedClosure.closureGroup

/-- **The schematic closure is an actual closed subgroup of the ambient affine
group**, not a subset of a bare type. -/
noncomputable def schematicClosureSubgroup (C : AmalgamatedEmbeddingClosureData D L E) :
    C.ambient.ClosedSubgroup :=
  C.contractedClosure.toClosedSubgroup

/-- **The closure really is embedded in the ambient group**: on every
algebra-valued point the inclusion of the schematic closure into the ambient
affine group is injective.  This is the honest content of the old bare
`embedding` field, and it is a theorem rather than a datum. -/
theorem schematicClosure_embedding_injective
    (C : AmalgamatedEmbeddingClosureData D L E) (A : Type*) [CommRing A] [Algebra D.R A] :
    Function.Injective
      (AffineGroupHopf.Hom.pointsMap (A := A) C.schematicClosureSubgroup.inclusion) :=
  C.schematicClosureSubgroup.inclusion_pointsMap_injective A

/-- **The schematic closure and the descended affine group are the same closed
subgroup**: their defining Hopf ideals in `O(ambient)` are equal.  This upgrades
the ideal equality `amalgamatedGroup_eq_schematicClosure` to the level of Hopf
ideals, which is what is needed to compare the two as affine groups. -/
theorem contractedClosure_toHopfIdeal_eq (C : AmalgamatedEmbeddingClosureData D L E) :
    C.contractedClosure.toHopfIdeal = C.descendedIdeal :=
  HopfIdeal.ext C.amalgamatedGroup_eq_schematicClosure.symm

/-- **The amalgamated group and the schematic closure are the same affine
group**: their coordinate Hopf algebras are isomorphic as bialgebras
(`≃ₐc[D.R]`), not merely as algebras.  The typed form of "the represented image
is the schematic closure". -/
noncomputable def descendedCoordEquivClosure
    (C : AmalgamatedEmbeddingClosureData D L E) :
    C.schematicClosureGroup.Coord ≃ₐc[D.R] E.DescendedAffineGroup.Coord :=
  (HopfIdeal.quotientCongrBialg C.contractedClosure_toHopfIdeal_eq).trans
    C.descendedCoordEquiv

end AmalgamatedEmbeddingClosureData

end FiniteAffineAmalgamDiagram
end VasiuICM

#print axioms VasiuICM.FiniteAffineAmalgamDiagram.globalCoordinateAlgebra_ext
#print axioms VasiuICM.FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData.amalgamatedGroup_eq_schematicClosure

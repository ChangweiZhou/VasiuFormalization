import RequestProject.Concrete.AffineGroupPoints
import RequestProject.Conditional.AffineAmalgamatedGroup

/-!
# AE.3 representability pilot: local affine groups represented by their Hopf algebras

`RequestProject/Conditional/AffineAmalgamatedGroup.lean` carries, side by side,

```lean
LocalAffineGroup : D.Index → Type uG
localGroup : ∀ i, Group (LocalAffineGroup i)
localCoordinateRing : D.Index → Type uA
localCoordinateRing_eq : ∀ i, localCoordinateRing i = D.Local i
```

— an abstract group and a coordinate ring with **nothing relating them**
(`GLOBAL_SOURCE_TYPE_CENSUS.md` §9).  This pilot repairs that defect in one
place, without touching the public diagram.

Here a local affine group *is* one `VasiuICM.AffineGroupHopf R` object: its
coordinate algebra is its own datum, and its ordinary group of points is
recovered as `.Points A`, never chosen independently.  From such data a genuine
`FiniteAffineAmalgamDiagram` is produced (`toDiagram`), so the pilot is
compatible with the existing public layer rather than a parallel universe.

## What is proved and what is not

On the equalizer `E` of the compatible local coordinate functions the pilot
proves the closure properties that actually follow from the hypotheses:

* `E` is an honest `Subalgebra R (∏ᵢ O(Gᵢ))` (the public layer only has a
  `Subring`);
* the counit descends (`descendedCounit`), because
  `ε_overlap ∘ restrict = ε_local`;
* the antipode descends (`descendedAntipode`), because a bialgebra map of Hopf
  algebras commutes with antipodes (`VasiuICM.bialgHom_comp_antipode`) and the
  antipode of a commutative Hopf algebra is an algebra map
  (`VasiuICM.AffineGroupPoints.antipodeAlgHom`).

The overlap symmetry is typed as an isomorphism of the overlap *affine groups*
(`≃ₐc[R]`, a `BialgEquiv`), not as a bare algebra equivalence; the underlying
`AlgEquiv` needed by the public, algebra-level diagram is derived
(`overlapAlgEquiv`), and a regression guard fails the build if the field is
weakened back to `≃ₐ[R]`.  The cover is nonempty by a structural field
(`indexNonempty`), so the descended counit needs no chart argument.

Two things do **not** follow, and are therefore not assumed anywhere:

* the **comultiplication** `Δ : E →ₐ[R] E ⊗_R E`.  What descends canonically
  lands in the equalizer of the `O(Gᵢ) ⊗ O(Gᵢ)`; landing in `E ⊗_R E` needs the
  canonical comparison map to be an isomorphism (an exactness/flatness
  hypothesis);
* **finite type** of `E` over `R`.

Consequently the descended affine group is produced by the constructor
`descendedAffineGroup`, which takes exactly those two missing ingredients as
explicit arguments.  `AffineGroupHopf` is not weakened, no `AffineGroupHopfLike`
relaxation is introduced, and nothing is smuggled in as a theorem field.  See
`AE3_HOPF_REPRESENTABILITY_MIGRATION_AUDIT.md` and
`AE3_HOPF_REPRESENTABILITY_PILOT_REPORT.md`.
-/

namespace VasiuICM

universe u uR uI uA w

open TensorProduct

/-- **Pilot AE.3 amalgamation datum in which every local and overlap object is
an actual affine group**, represented by its coordinate Hopf algebra.

Compare `LocalAffineGroupDescentData`: the triple
`LocalAffineGroup / localGroup / localCoordinateRing` is replaced by the single
field `localGroup : Index → AffineGroupHopf R`.  There is no way to choose an
abstract group unrelated to a coordinate ring, because there is only one
object. -/
structure AE3RepresentedAmalgamPilot where
  /-- The base ring.  Deliberately generic: the AE.3 layer is not over `ℚ`. -/
  R : Type uR
  /-- The base is a commutative ring. -/
  [commRingR : CommRing R]
  /-- The finite index set of the cover. -/
  Index : Type uI
  /-- The cover is finite. -/
  [indexFintype : Fintype Index]
  /-- Indices can be compared. -/
  [indexDecidableEq : DecidableEq Index]
  /-- **The cover is nonempty.**

  In the source (Vasiu, §4.3.6–4.3.7) the cover is a cover of an actual
  nonempty affine group scheme, so it has at least one chart.  The requirement
  is recorded once, here, rather than being smuggled in as a chosen index
  argument of the individual descent constructions: with an empty index set the
  equalizer is the zero ring and admits no counit `E →ₐ[R] R` at all unless `R`
  itself is the zero ring, so an empty cover is not a degenerate case of the
  same theory. -/
  [indexNonempty : Nonempty Index]
  /-- The local affine groups, each an actual finite-type affine group over
  `R` given by its coordinate Hopf algebra. -/
  localGroup : Index → AffineGroupHopf.{uR, uA} R
  /-- The overlap affine groups. -/
  overlapGroup : Index → Index → AffineGroupHopf.{uR, uA} R
  /-- Restriction to the overlap from the left factor, as a morphism of affine
  groups `overlapGroup i j → localGroup i` (i.e. contravariantly a bialgebra map
  `O(localGroup i) → O(overlapGroup i j)`). -/
  restrictLeft : ∀ i j, AffineGroupHopf.Hom (overlapGroup i j) (localGroup i)
  /-- Restriction to the overlap from the right factor. -/
  restrictRight : ∀ i j, AffineGroupHopf.Hom (overlapGroup i j) (localGroup j)
  /-- **The overlap symmetry, as an isomorphism of the overlap affine groups.**

  The two sides are the coordinate Hopf algebras of affine groups, so a symmetry
  of the overlaps is an isomorphism of affine groups, i.e. a *bialgebra*
  equivalence `≃ₐc[R]` (compatibility with the antipodes is then automatic, by
  `VasiuICM.bialgHom_comp_antipode`).  A bare `AlgEquiv` would only be an
  isomorphism of the underlying affine *schemes* and would not preserve the
  group law; the weaker version is derived below (`overlapAlgEquiv`) for the
  interface with the public diagram, which is typed at the algebra level. -/
  overlapSymm : ∀ i j, (overlapGroup i j).Coord ≃ₐc[R] (overlapGroup j i).Coord
  /-- The symmetry exchanges the two restrictions. -/
  overlapSymm_left : ∀ i j a, overlapSymm i j (restrictLeft i j a) = restrictRight j i a
  /-- The symmetry exchanges the two restrictions. -/
  overlapSymm_right : ∀ i j a, overlapSymm i j (restrictRight i j a) = restrictLeft j i a
  /-- Triple overlaps; only their algebra structure is used, for the cocycle. -/
  TripleOverlap : Index → Index → Index → Type uA
  /-- Triple overlaps are commutative rings. -/
  [tripleCommRing : ∀ i j k, CommRing (TripleOverlap i j k)]
  /-- Triple overlaps are `R`-algebras. -/
  [tripleAlgebra : ∀ i j k, Algebra R (TripleOverlap i j k)]
  /-- Comparison of a double overlap with a triple overlap. -/
  overlapToTripleLeft : ∀ i j k, (overlapGroup i j).Coord →ₐ[R] TripleOverlap i j k
  /-- Comparison of a double overlap with a triple overlap. -/
  overlapToTripleRight : ∀ i j k, (overlapGroup i k).Coord →ₐ[R] TripleOverlap i j k
  /-- The triple-overlap cocycle condition. -/
  cocycle : ∀ i j k a,
    overlapToTripleLeft i j k (restrictLeft i j a) =
      overlapToTripleRight i j k (restrictLeft i k a)

namespace AE3RepresentedAmalgamPilot

attribute [instance] commRingR indexFintype indexDecidableEq indexNonempty tripleCommRing
  tripleAlgebra

variable (P : AE3RepresentedAmalgamPilot.{uR, uI, uA})

/-- **The underlying algebra equivalence of the overlap symmetry.**

The pilot's `overlapSymm` is an isomorphism of affine groups (a `BialgEquiv`);
this is its underlying algebra equivalence, which is all the public
`FiniteAffineAmalgamDiagram` interface is typed to receive.  Going in this
direction is a *forgetting*, so the represented pilot cannot silently fall back
to a bare algebra equivalence: a `BialgEquiv` must be supplied to build the
datum. -/
def overlapAlgEquiv (i j : P.Index) :
    (P.overlapGroup i j).Coord ≃ₐ[P.R] (P.overlapGroup j i).Coord :=
  (P.overlapSymm i j).toAlgEquiv

@[simp]
theorem overlapAlgEquiv_apply (i j : P.Index) (a : (P.overlapGroup i j).Coord) :
    P.overlapAlgEquiv i j a = P.overlapSymm i j a := rfl

/-- The overlap symmetry preserves the comultiplication, i.e. it is a morphism
of affine groups and not only of the underlying affine schemes.  This is the
content that a bare `AlgEquiv` would lose. -/
theorem overlapSymm_comul (i j : P.Index) (a : (P.overlapGroup i j).Coord) :
    Coalgebra.comul (R := P.R) (P.overlapSymm i j a)
      = TensorProduct.map ((P.overlapSymm i j).toBialgHom : _ →ₗ[P.R] _)
          ((P.overlapSymm i j).toBialgHom : _ →ₗ[P.R] _)
          (Coalgebra.comul (R := P.R) a) :=
  (LinearMap.congr_fun
    (CoalgHomClass.map_comp_comul ((P.overlapSymm i j).toBialgHom)) a).symm

/-- The overlap symmetry preserves the counit. -/
theorem overlapSymm_counit (i j : P.Index) (a : (P.overlapGroup i j).Coord) :
    Coalgebra.counit (R := P.R) (P.overlapSymm i j a) = Coalgebra.counit (R := P.R) a :=
  LinearMap.congr_fun
    (CoalgHomClass.counit_comp ((P.overlapSymm i j).toBialgHom)) a

/-- The overlap symmetry commutes with the antipodes, i.e. it preserves
inversion.  This is automatic for a bialgebra map of Hopf algebras. -/
theorem overlapSymm_antipode (i j : P.Index) (a : (P.overlapGroup i j).Coord) :
    P.overlapSymm i j (HopfAlgebra.antipode P.R a)
      = HopfAlgebra.antipode P.R (P.overlapSymm i j a) :=
  LinearMap.congr_fun (bialgHom_comp_antipode ((P.overlapSymm i j).toBialgHom)) a

/-- The ordinary group of `A`-points of the local affine group at `i`.  This is
*derived* from the coordinate Hopf algebra; it is not an independent choice. -/
noncomputable abbrev localPoints (i : P.Index) (A : Type w) [CommRing A] [Algebra P.R A] :
    Type max uA w :=
  (P.localGroup i).Points A

/-- **The pilot data induce an honest `FiniteAffineAmalgamDiagram`**, whose local
coordinate algebras are, by construction, the coordinate algebras of actual
affine groups.  This is the linkage the public layer is missing. -/
def toDiagram : FiniteAffineAmalgamDiagram where
  R := P.R
  commRingR := P.commRingR
  Index := P.Index
  indexFintype := P.indexFintype
  indexDecidableEq := P.indexDecidableEq
  Local i := (P.localGroup i).Coord
  localCommRing _ := inferInstance
  localAlgebra _ := inferInstance
  Overlap i j := (P.overlapGroup i j).Coord
  overlapCommRing _ _ := inferInstance
  overlapAlgebra _ _ := inferInstance
  restrictLeft i j := (P.restrictLeft i j : (P.localGroup i).Coord →ₐ[P.R] _)
  restrictRight i j := (P.restrictRight i j : (P.localGroup j).Coord →ₐ[P.R] _)
  overlapSymm := P.overlapAlgEquiv
  overlapSymm_left := P.overlapSymm_left
  overlapSymm_right := P.overlapSymm_right
  TripleOverlap := P.TripleOverlap
  tripleCommRing := P.tripleCommRing
  tripleAlgebra := P.tripleAlgebra
  overlapToTripleLeft := P.overlapToTripleLeft
  overlapToTripleRight := P.overlapToTripleRight
  cocycle := P.cocycle

@[simp]
theorem toDiagram_Local (i : P.Index) : P.toDiagram.Local i = (P.localGroup i).Coord := rfl

/-- **The compatible-family equalizer as an actual `R`-subalgebra** of the
product of the local coordinate algebras.  The public layer only builds the
underlying subring. -/
def equalizerSubalgebra : Subalgebra P.R (∀ i, (P.localGroup i).Coord) where
  carrier := {a | ∀ i j, P.restrictLeft i j (a i) = P.restrictRight i j (a j)}
  mul_mem' := by
    intro a b ha hb i j
    show P.restrictLeft i j (a i * b i) = P.restrictRight i j (a j * b j)
    rw [map_mul, map_mul, ha i j, hb i j]
  add_mem' := by
    intro a b ha hb i j
    show P.restrictLeft i j (a i + b i) = P.restrictRight i j (a j + b j)
    rw [map_add, map_add, ha i j, hb i j]
  one_mem' := by intro i j; simp
  zero_mem' := by intro i j; simp
  algebraMap_mem' := by
    intro r i j
    show P.restrictLeft i j (algebraMap P.R _ r) = P.restrictRight i j (algebraMap P.R _ r)
    rw [AlgHomClass.commutes, AlgHomClass.commutes]

/-- The equalizer subalgebra has the same elements as the equalizer subring the
public layer constructs: the pilot really refines the existing object. -/
theorem coe_equalizerSubalgebra :
    (P.equalizerSubalgebra : Set (∀ i, (P.localGroup i).Coord))
      = (P.toDiagram.globalCoordinateAlgebra : Set (∀ i, P.toDiagram.Local i)) := rfl

/-- The equalizer, as a type. -/
abbrev Equalizer : Type max uA uI := P.equalizerSubalgebra

theorem mem_equalizer_iff (a : ∀ i, (P.localGroup i).Coord) :
    a ∈ P.equalizerSubalgebra ↔
      ∀ i j, P.restrictLeft i j (a i) = P.restrictRight i j (a j) := Iff.rfl

/-! ### Closure property 1: the counit descends -/

/-- On a compatible family the local counits all agree: the counit descends to
the equalizer. -/
theorem counit_apply_eq (a : P.Equalizer) (i j : P.Index) :
    Coalgebra.counit (R := P.R) (a.1 i) = Coalgebra.counit (R := P.R) (a.1 j) := by
  have hL : Coalgebra.counit (R := P.R) (P.restrictLeft i j (a.1 i))
      = Coalgebra.counit (R := P.R) (a.1 i) :=
    LinearMap.congr_fun (CoalgHomClass.counit_comp
      (P.restrictLeft i j : (P.localGroup i).Coord →ₐc[P.R] _)) (a.1 i)
  have hR : Coalgebra.counit (R := P.R) (P.restrictRight i j (a.1 j))
      = Coalgebra.counit (R := P.R) (a.1 j) :=
    LinearMap.congr_fun (CoalgHomClass.counit_comp
      (P.restrictRight i j : (P.localGroup j).Coord →ₐc[P.R] _)) (a.1 j)
  rw [← hL, ← hR, a.2 i j]

/-- **The descended counit computed at a chosen chart** `ε : E →ₐ[R] R`, i.e.
the identity section of the descended affine group read off at the index `i₀`;
`counit_apply_eq` shows the choice is irrelevant, and `descendedCounit` below is
the index-free version obtained from the structural nonemptiness of the
cover. -/
def descendedCounitAt (i₀ : P.Index) : P.Equalizer →ₐ[P.R] P.R where
  toFun a := Coalgebra.counit (R := P.R) (a.1 i₀)
  map_one' := by simp
  map_mul' a b := by
    show Coalgebra.counit (R := P.R) (a.1 i₀ * b.1 i₀) = _
    simp [Bialgebra.counit_mul]
  map_zero' := by simp
  map_add' a b := by
    show Coalgebra.counit (R := P.R) (a.1 i₀ + b.1 i₀) = _
    simp
  commutes' r := by
    show Coalgebra.counit (R := P.R) (algebraMap P.R (P.localGroup i₀).Coord r) = r
    simp

theorem descendedCounitAt_eq (i₀ i₁ : P.Index) :
    P.descendedCounitAt i₀ = P.descendedCounitAt i₁ := by
  ext a
  exact P.counit_apply_eq a i₀ i₁

/-- **The descended counit** `ε : E →ₐ[R] R`, with no chart argument.

The chart is supplied by the structural field `indexNonempty` — the source cover
is nonempty — and `descendedCounit_eq` shows that the resulting map does not
depend on which chart the choice produces.  This is why nonemptiness is a field
of the pilot datum rather than an argument scattered over the individual
constructions. -/
noncomputable def descendedCounit : P.Equalizer →ₐ[P.R] P.R :=
  P.descendedCounitAt (Classical.arbitrary P.Index)

/-- The index-free descended counit agrees with the one computed at any
chart. -/
theorem descendedCounit_eq (i₀ : P.Index) : P.descendedCounit = P.descendedCounitAt i₀ :=
  P.descendedCounitAt_eq _ _

/-! ### Closure property 2: the antipode descends -/

/-- The local antipodes preserve compatibility, because a bialgebra map between
Hopf algebras commutes with the antipodes. -/
theorem antipode_mem_equalizer (a : P.Equalizer) :
    (fun i => HopfAlgebra.antipode P.R (a.1 i)) ∈ P.equalizerSubalgebra := by
  intro i j
  have hL : P.restrictLeft i j (HopfAlgebra.antipode P.R (a.1 i))
      = HopfAlgebra.antipode P.R (P.restrictLeft i j (a.1 i)) :=
    LinearMap.congr_fun (AffineGroupHopf.Hom.comp_antipode (P.restrictLeft i j)) (a.1 i)
  have hR : P.restrictRight i j (HopfAlgebra.antipode P.R (a.1 j))
      = HopfAlgebra.antipode P.R (P.restrictRight i j (a.1 j)) :=
    LinearMap.congr_fun (AffineGroupHopf.Hom.comp_antipode (P.restrictRight i j)) (a.1 j)
  show P.restrictLeft i j (HopfAlgebra.antipode P.R (a.1 i))
    = P.restrictRight i j (HopfAlgebra.antipode P.R (a.1 j))
  rw [hL, hR, a.2 i j]

/-- **The descended antipode**, i.e. inversion of the descended affine group, as
an actual algebra endomorphism of the equalizer. -/
noncomputable def descendedAntipode : P.Equalizer →ₐ[P.R] P.Equalizer where
  toFun a := ⟨fun i => HopfAlgebra.antipode P.R (a.1 i), P.antipode_mem_equalizer a⟩
  map_one' := by
    apply Subtype.ext
    funext i
    simp
  map_mul' a b := by
    apply Subtype.ext
    funext i
    exact AffineGroupPoints.antipode_mul (a.1 i) (b.1 i)
  map_zero' := by
    apply Subtype.ext
    funext i
    simp
  map_add' a b := by
    apply Subtype.ext
    funext i
    simp
  commutes' r := by
    apply Subtype.ext
    funext i
    show HopfAlgebra.antipode P.R (algebraMap P.R (P.localGroup i).Coord r) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      HopfAlgebra.antipode_one (R := P.R) (A := (P.localGroup i).Coord)]
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem descendedAntipode_coe (a : P.Equalizer) (i : P.Index) :
    (P.descendedAntipode a).1 i = HopfAlgebra.antipode P.R (a.1 i) := rfl

/-! ### The descended affine group

The two ingredients the hypotheses do **not** provide — the descended
comultiplication (equivalently a `HopfAlgebra R E` structure) and finite type of
`E` — are explicit arguments here.  Nothing is assumed. -/

/-- **The exact missing descent input.**

The equalizer `E` already carries its `CommRing` and `Algebra R` structure as a
subalgebra of the product of the local coordinate algebras, and the pilot proves
that the counit and the antipode descend to it.  What does *not* follow from the
hypotheses is a comultiplication `E →ₐ[R] E ⊗[R] E`, i.e. a `HopfAlgebra R E`
structure **compatible with the subalgebra structure** (`algebra_compat`), and
finite type of `E` over `R`.

Those two are the fields of this structure, so a caller must supply the genuine
descent theorems; the pilot never assumes them, and `AffineGroupHopf` is not
weakened to accommodate their absence. -/
structure EqualizerHopfDescent where
  /-- A Hopf algebra structure on the compatible-family equalizer. -/
  hopf : HopfAlgebra P.R P.Equalizer
  /-- It must refine the algebra structure the equalizer already has as a
  subalgebra of the product of the local coordinate algebras; otherwise the
  descended counit and antipode constructed above would be about a different
  algebra. -/
  algebra_compat :
    (@Bialgebra.toAlgebra P.R P.Equalizer _ _ hopf.toBialgebra)
      = P.equalizerSubalgebra.algebra
  /-- Finite-type descent, the second missing theorem. -/
  finiteType : Algebra.FiniteType P.R P.Equalizer

/-- **The descended affine group of the pilot cover**, packaged as an actual
`AffineGroupHopf R` object.

Its coordinate algebra *is* the compatible-family equalizer, so it is impossible
to pair an abstract descended group with an unrelated coordinate ring: there is
only one object, and its abstract group of points is
`descendedAffineGroup.Points A`. -/
def descendedAffineGroup (D : P.EqualizerHopfDescent) :
    AffineGroupHopf.{uR, max uA uI} P.R where
  Coord := P.Equalizer
  commRingCoord := inferInstance
  hopfCoord := D.hopf
  finiteTypeCoord := by rw [D.algebra_compat]; exact D.finiteType

@[simp]
theorem descendedAffineGroup_Coord (D : P.EqualizerHopfDescent) :
    (P.descendedAffineGroup D).Coord = P.Equalizer := rfl

/-- The abstract group of `A`-points of the descended affine group.  It is
**derived** from the coordinate Hopf algebra; the pilot offers no way to choose
it independently. -/
noncomputable abbrev descendedPoints (D : P.EqualizerHopfDescent)
    (A : Type w) [CommRing A] [Algebra P.R A] : Type max uA uI w :=
  (P.descendedAffineGroup D).Points A

/-- **The canonical evaluation of the equalizer at the index `i`**, i.e. the
coordinate-algebra map `O(G_i) → E`'s partner: the map dual to the inclusion of
the local affine group into the descended one.  It is constructed from the
equalizer, not assumed. -/
def equalizerEval (i : P.Index) : P.Equalizer →ₐ[P.R] (P.localGroup i).Coord :=
  (Pi.evalAlgHom P.R (fun i => (P.localGroup i).Coord) i).comp P.equalizerSubalgebra.val

@[simp]
theorem equalizerEval_apply (i : P.Index) (a : P.Equalizer) :
    P.equalizerEval i a = a.1 i := rfl

/-- The same evaluation, read on the coordinate algebra of the descended affine
group.  This is where `EqualizerHopfDescent.algebra_compat` is used. -/
def descendedEval (D : P.EqualizerHopfDescent) (i : P.Index) :
    (P.descendedAffineGroup D).Coord →ₐ[P.R] (P.localGroup i).Coord := by
  show @AlgHom P.R P.Equalizer _ _ _ _
    (@Bialgebra.toAlgebra P.R P.Equalizer _ _ D.hopf.toBialgebra) _
  rw [D.algebra_compat]
  exact P.equalizerEval i

/-- The point of the descended group induced by a point of the local group at
`i`, obtained by restricting along `descendedEval`.  This is the pilot's
replacement for the abstract `localPullback` field: it is constructed, not
assumed. -/
noncomputable def descendedPointsRestrict (D : P.EqualizerHopfDescent)
    (i : P.Index) {A : Type w} [CommRing A] [Algebra P.R A]
    (f : P.localPoints i A) : P.descendedPoints D A :=
  AffineGroupHopf.Points.ofAlgHom
    ((AffineGroupHopf.Points.toAlgHom f).comp (P.descendedEval D i))

end AE3RepresentedAmalgamPilot

/-! ## Anti-vacuity: the pilot datum is inhabited by a genuine affine group

The pilot structure is not an empty shell: the one-chart cover of the
multiplicative group `G_m = Spec k[T, T⁻¹]` is an instance of it, and its
compatible-family equalizer is the whole coordinate algebra of `G_m`. -/

/-- **The one-chart cover of the multiplicative group** as an instance of the
pilot amalgamation datum.  Every local and overlap object is the genuine affine
group `G_m` over `k`, represented by the Laurent polynomial Hopf algebra. -/
noncomputable def multiplicativeGroupPilot (k : Type u) [CommRing k] :
    AE3RepresentedAmalgamPilot.{u, u, u} where
  R := k
  Index := PUnit
  localGroup _ := AffineGroupHopf.multiplicativeGroup k
  overlapGroup _ _ := AffineGroupHopf.multiplicativeGroup k
  restrictLeft _ _ := BialgHom.id k (LaurentPolynomial k)
  restrictRight _ _ := BialgHom.id k (LaurentPolynomial k)
  overlapSymm _ _ := BialgEquiv.refl k (LaurentPolynomial k)
  overlapSymm_left _ _ _ := rfl
  overlapSymm_right _ _ _ := rfl
  TripleOverlap _ _ _ := LaurentPolynomial k
  overlapToTripleLeft _ _ _ := AlgHom.id k (LaurentPolynomial k)
  overlapToTripleRight _ _ _ := AlgHom.id k (LaurentPolynomial k)
  cocycle _ _ _ _ := rfl

@[simp]
theorem multiplicativeGroupPilot_localGroup_Coord (k : Type u) [CommRing k] (i : PUnit) :
    ((multiplicativeGroupPilot k).localGroup i).Coord = LaurentPolynomial k := rfl

/-- On the one-chart cover every family is compatible: the equalizer is the whole
product.  So the descended coordinate algebra really is `k[T, T⁻¹]`, not a
degenerate ring. -/
theorem multiplicativeGroupPilot_equalizer_eq_top (k : Type u) [CommRing k] :
    (multiplicativeGroupPilot k).equalizerSubalgebra = ⊤ := by
  ext a
  simp only [Algebra.mem_top, iff_true]
  intro i j
  have hij : i = j := Subsingleton.elim (α := PUnit) i j
  subst hij
  rfl

/-- The descended coordinate algebra of the one-chart `G_m` cover is nontrivial:
the pilot's equalizer is not the zero ring. -/
theorem multiplicativeGroupPilot_equalizer_nontrivial (k : Type u) [CommRing k] [Nontrivial k] :
    Nontrivial (multiplicativeGroupPilot k).Equalizer := by
  refine ⟨⟨0, ⟨fun _ => 1, ?_⟩, ?_⟩⟩
  · intro i j
    have hij : i = j := Subsingleton.elim (α := PUnit) i j
    subst hij
    rfl
  · intro h
    have h2 := congrFun (Subtype.ext_iff.mp h) PUnit.unit
    simp at h2

end VasiuICM

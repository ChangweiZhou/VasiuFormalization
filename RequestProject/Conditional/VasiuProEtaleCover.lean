import RequestProject.Concrete.FiniteEtaleTower
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Creates

/-!
# Vasiu's pro-étale covers as actual inverse limits of finite étale covers

## The source clause

The preabelian transfer in
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` (Job C)
uses the actual **definition** developed here, read off from what Vasiu and GST mean
by a pro-étale cover — never from the modern pro-étale site, which pinned
Mathlib does not have and which is *not* what the source uses.

What the source means (see the source discussion in
`RequestProject/Concrete/FiniteEtaleTower.lean`):

* [GST, §8.2.3, proof] — `𝓝` is a pro-étale cover of `𝓝/H^(p)`, the finite
  levels `𝓝₁/H₁^(p)` are étale covers of `𝓝/H^(p)`, and "if `H₁'^(p)` is a
  compact open subgroup of `H₁^(p)`, then the natural epimorphism
  `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale cover";
* [Va3, 2.9 Warning] the morphism is "pro-finite";
* [Va3, 3.2.2 1), 3.2.14] the object is a "projective limit of smooth schemes
  of finite type over `O` having étale transition `O`-morphisms".

So: `X → Y` is a pro-étale cover in Vasiu's sense exactly when `X` is the
**inverse limit** of a cofiltered system of **étale covers** of `Y`, compatibly
with the given morphism, the limit morphism itself being surjective.  That is
what `VasiuICM.ProEtale.VasiuProEtaleCoverData` is: actual data, never a free
predicate.

## Design: where the limit lives

The tower is a diagram in the actual category `Over Y` of actual `Y`-schemes;
its apex therefore automatically carries the actual structure morphism to `Y`,
and no auxiliary "independence of the level" argument is needed.  Because the
index category of a tower is cofiltered, hence connected, and because
`CategoryTheory.Over.forget` creates (and preserves) connected limits, limits
of the tower in `Over Y` and in `Scheme` determine each other; both directions
are used below.

Pinned Mathlib does not provide arbitrary cofiltered limits of schemes, and no
limit is faked here: the limit cone is *data* in `ProEtaleRealization`, and the
one case in which the repository can *construct* it — the affine case, where
the limit is the actual `Spec` of the actual colimit of the coordinate rings —
is proved (`hasLimit_diagram_of_affine`).

## Contents

* `ProEtaleRealization` — an actual limit cone of an actual tower, with actual
  surjectivity of the actual structure morphism;
* `VasiuProEtaleCoverData f` / `IsVasiuProEtaleCover f` — the source-facing
  notion;
* `isVasiuProEtaleCover_of_etale_surjective`, `isVasiuProEtaleCover_id` — a
  finite étale cover is a one-stage pro-cover;
* `IsVasiuProEtaleCover.of_isPullback` — actual base change (GST §8.2.4 uses
  the pro-étale cover after base change to `O_(v₂)`);
* `IsVasiuProEtaleCover.postcompose` — composition with an actual étale cover
  of the base (GST §8.2.3: `𝓝₁ → 𝓝₁/H₁^(p) → 𝓝/H^(p)`);
* `ProEtaleRealization.reindex` — cofinal reindexing;
* `hasLimit_diagram_of_affine` — actual construction of the limit in the affine
  case;
* `isVasiuProEtaleCover_specZ_id` (inhabited) and
  `not_isVasiuProEtaleCover_emptyTo` (a morphism that provably cannot carry the
  structure, because surjectivity fails).
-/

namespace VasiuICM
namespace ProEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {X Y Y' Z : Scheme.{u}}

/-! ## 1. Realization of a tower as an actual limit -/

/-- **An actual realization of a finite-level étale tower**: an actual limit
cone of the actual diagram of `Y`-schemes, whose apex's actual structure
morphism to `Y` is actually surjective.

This is the content of "`X` is the projective limit of the finite levels and
`X → Y` is a cover" in [Va3, 3.2.2 1)] and [GST §8.2.3]. -/
structure ProEtaleRealization {Y : Scheme.{u}} (T : FiniteEtaleTower Y) where
  /-- The actual cone over the actual tower, in the category of `Y`-schemes. -/
  cone : Cone T.overDiagram
  /-- The cone is an actual limit cone: `X = lim X_i`. -/
  isLimit : IsLimit cone
  /-- The resulting morphism to the base is an actual cover: it is actually
  surjective. -/
  cover_surjective : Surjective cone.pt.hom
  /-- The resulting morphism to the base is an actual cover: it is actually
  flat.  Together with `cover_surjective` this is the faithful flatness which
  the word "cover" carries in [Va3, 3.2.2 1)] and [GST, §8.2.3]: a cofiltered
  limit of étale covers is faithfully flat.  Pinned Mathlib does not construct
  general cofiltered limits of schemes, so both halves are carried as data of
  the realization.  For towers of affine schemes they are theorems
  (`ProEtale.FiniteEtaleTower.limit_hom_flat`, `limit_hom_surjective`). -/
  cover_flat : Flat cone.pt.hom

namespace ProEtaleRealization

variable {T : FiniteEtaleTower Y} (R : ProEtaleRealization T)

/-- The actual limit scheme `X = lim X_i`. -/
def carrier : Scheme.{u} := R.cone.pt.left

/-- The actual morphism `X ⟶ Y` of the pro-étale cover. -/
def structureMorphism : R.carrier ⟶ Y := R.cone.pt.hom

/-- **Finite-level projection**: the actual morphism `X ⟶ X_i` to the level
`i`. -/
def proj (i : T.Level) : R.carrier ⟶ T.obj i := (R.cone.π.app (Opposite.op i)).left

/-- **Finite-level projection compatibility with the base**: each projection is
an actual morphism of `Y`-schemes. -/
@[simp]
theorem proj_toBase (i : T.Level) : R.proj i ≫ T.toBase i = R.structureMorphism :=
  Over.w (R.cone.π.app (Opposite.op i))

/-- **Finite-level projection compatibility with the transitions**: the actual
projections are actually compatible with the actual transition morphisms of the
tower. -/
@[simp]
theorem proj_transition {i j : T.Level} (h : i ≤ j) :
    R.proj j ≫ T.transition h = R.proj i := by
  have := R.cone.w (Quiver.Hom.op (homOfLE h))
  exact congrArg CommaMorphism.left this

/-- The structure morphism of a realization is actually surjective. -/
theorem structureMorphism_surjective : Surjective R.structureMorphism :=
  R.cover_surjective

/-- The structure morphism of a realization is actually flat. -/
theorem structureMorphism_flat : Flat R.structureMorphism :=
  R.cover_flat

end ProEtaleRealization

/-! ## 2. The source-facing notion -/

/-- **`f : X ⟶ Y` is a pro-étale cover in Vasiu's sense** — the actual data.

Its content is: an actual finite-level étale tower over `Y`, an actual limit
realization of that tower, and an actual identification of `X` with the limit
under which `f` is the actual structure morphism.  Nothing here is a
caller-chosen predicate. -/
structure VasiuProEtaleCoverData (f : X ⟶ Y) where
  /-- The actual finite-level étale tower of GST §8.2.3. -/
  tower : FiniteEtaleTower Y
  /-- Its actual realization as an inverse limit. -/
  realization : ProEtaleRealization tower
  /-- The actual identification of the source with the limit. -/
  iso : X ≅ realization.carrier
  /-- Under that identification `f` is the actual limit structure morphism. -/
  iso_hom_structureMorphism : iso.hom ≫ realization.structureMorphism = f

/-- **`f` is a pro-étale cover in Vasiu's sense**: the concrete data above
exists. This is the concrete predicate used by the production carrier. -/
def IsVasiuProEtaleCover (f : X ⟶ Y) : Prop := Nonempty (VasiuProEtaleCoverData f)

namespace VasiuProEtaleCoverData

variable {f : X ⟶ Y}

/-- A Vasiu pro-étale cover is in particular actually flat — the flat half of
the faithful flatness which the word "cover" carries in [Va3, 3.2.2 1)]. -/
theorem flat (D : VasiuProEtaleCoverData f) : Flat f := by
  rw [← D.iso_hom_structureMorphism]
  haveI : Flat D.realization.structureMorphism := D.realization.cover_flat
  haveI : IsIso D.iso.hom := inferInstance
  infer_instance

/-- A Vasiu pro-étale cover is in particular an actual surjection — the "cover"
half of the source's terminology. -/
theorem surjective (D : VasiuProEtaleCoverData f) : Surjective f := by
  rw [← D.iso_hom_structureMorphism]
  haveI : Surjective D.realization.structureMorphism := D.realization.cover_surjective
  haveI : IsIso D.iso.hom := inferInstance
  infer_instance

/-- The actual finite-level factorizations of a Vasiu pro-étale cover:
`f` factors through every level `X_i` by an actual morphism. -/
theorem exists_level_factorization (D : VasiuProEtaleCoverData f) (i : D.tower.Level) :
    ∃ p : X ⟶ D.tower.obj i, p ≫ D.tower.toBase i = f :=
  ⟨D.iso.hom ≫ D.realization.proj i, by
    rw [Category.assoc, D.realization.proj_toBase, D.iso_hom_structureMorphism]⟩

end VasiuProEtaleCoverData

/-- A Vasiu pro-étale cover is actually flat. -/
theorem IsVasiuProEtaleCover.flat {f : X ⟶ Y} (h : IsVasiuProEtaleCover f) : Flat f :=
  h.elim fun D => D.flat

/-- A Vasiu pro-étale cover is an actual surjection. -/
theorem IsVasiuProEtaleCover.surjective {f : X ⟶ Y} (h : IsVasiuProEtaleCover f) :
    Surjective f :=
  h.elim fun D => D.surjective

/-- The notion only depends on the morphism up to precomposition with an actual
isomorphism. -/
theorem isVasiuProEtaleCover_of_iso {X' : Scheme.{u}} {f : X ⟶ Y} (e : X' ≅ X)
    (h : IsVasiuProEtaleCover f) : IsVasiuProEtaleCover (e.hom ≫ f) := by
  obtain ⟨D⟩ := h
  exact ⟨{ tower := D.tower
           realization := D.realization
           iso := e ≪≫ D.iso
           iso_hom_structureMorphism := by
             simp [D.iso_hom_structureMorphism] }⟩

/-! ## 3. One-stage covers: an étale cover is pro-étale -/

section OneStage

/-- The unique object of the (opposite of the) one-element index set is
initial. -/
def punitOpIsInitial : IsInitial (Opposite.op (PUnit.unit : PUnit.{u + 1})) :=
  IsInitial.ofUniqueHom
    (fun _ => Quiver.Hom.op (homOfLE (le_of_eq (Subsingleton.elim _ _))))
    (fun _ _ => Subsingleton.elim _ _)

/-- **A single actual étale cover is an actual one-stage pro-étale cover**:
the realization is the trivial limit of the one-object tower. -/
noncomputable def ofCoverRealization (f : X ⟶ Y) (hf : Etale f) (hf' : Surjective f) :
    ProEtaleRealization (FiniteEtaleTower.ofCover f hf hf') where
  cone := coneOfDiagramInitial punitOpIsInitial _
  isLimit := limitOfDiagramInitial punitOpIsInitial _
  cover_surjective := hf'
  cover_flat := by
    haveI : Etale f := hf
    exact (inferInstance : Flat f)

/-- **An actual étale surjection is a Vasiu pro-étale cover.** This implication
is a theorem, rather than a field of the model-geometry boundary. -/
theorem isVasiuProEtaleCover_of_etale_surjective (f : X ⟶ Y) (hf : Etale f)
    (hf' : Surjective f) : IsVasiuProEtaleCover f :=
  ⟨{ tower := FiniteEtaleTower.ofCover f hf hf'
     realization := ofCoverRealization f hf hf'
     iso := Iso.refl X
     iso_hom_structureMorphism := Category.id_comp _ }⟩

/-- **The identity morphism is a Vasiu pro-étale cover** (the trivial
one-stage tower). -/
theorem isVasiuProEtaleCover_id (Y : Scheme.{u}) : IsVasiuProEtaleCover (𝟙 Y) :=
  isVasiuProEtaleCover_of_etale_surjective _ inferInstance inferInstance

end OneStage

/-- **Every finite level of a tower is itself a Vasiu pro-étale cover of the
base** (a one-stage cover). -/
theorem isVasiuProEtaleCover_toBase {T : FiniteEtaleTower Y} (i : T.Level) :
    IsVasiuProEtaleCover (T.toBase i) :=
  isVasiuProEtaleCover_of_etale_surjective _ (T.toBase_etale i) (T.toBase_surjective i)

/-- **Every transition morphism of a tower is a Vasiu pro-étale cover.**  This
is the statement that Job C could only obtain from its external boundary
(`gst_8_2_3_transition_isProEtaleCover`): here it is proved from actual
étaleness (itself derived) and actual surjectivity. -/
theorem isVasiuProEtaleCover_transition {T : FiniteEtaleTower Y} {i j : T.Level}
    (h : i ≤ j) : IsVasiuProEtaleCover (T.transition h) :=
  isVasiuProEtaleCover_of_etale_surjective _ inferInstance (T.transition_surjective h)

/-! ## 4. Absorbing an étale cover of the base -/

/-- **Composition of a realization with an actual étale cover of the base.**
The scheme and the limit are unchanged; only the base is changed.  Uses that
`Over.forget` both preserves and reflects connected limits. -/
noncomputable def ProEtaleRealization.postcompose {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T) (g : Y ⟶ Z) (hg : Etale g) (hg' : Surjective g) :
    ProEtaleRealization (T.postcompose g hg hg') where
  cone := (Over.map g).mapCone R.cone
  isLimit := by
    refine isLimitOfReflects (Over.forget Z) ?_
    have h1 : IsLimit ((Over.forget Y).mapCone R.cone) := isLimitOfPreserves _ R.isLimit
    exact h1
  cover_surjective := by
    haveI := R.cover_surjective
    haveI := hg'
    exact inferInstanceAs (Surjective (R.cone.pt.hom ≫ g))
  cover_flat := by
    haveI := R.cover_flat
    haveI : Etale g := hg
    exact inferInstanceAs (Flat (R.cone.pt.hom ≫ g))

/-- **A Vasiu pro-étale cover composed with an actual étale cover is a Vasiu
pro-étale cover.**  This is the stability used in [GST §8.2.3]: `𝓝₁` is a
pro-étale cover of `𝓝₁/H₁^(p)` and `𝓝₁/H₁^(p)` is an étale cover of
`𝓝/H^(p)`. -/
theorem IsVasiuProEtaleCover.postcompose {f : X ⟶ Y} (h : IsVasiuProEtaleCover f)
    (g : Y ⟶ Z) (hg : Etale g) (hg' : Surjective g) : IsVasiuProEtaleCover (f ≫ g) := by
  obtain ⟨D⟩ := h
  exact ⟨{ tower := D.tower.postcompose g hg hg'
           realization := D.realization.postcompose g hg hg'
           iso := D.iso
           iso_hom_structureMorphism := by
             show D.iso.hom ≫ D.realization.cone.pt.hom ≫ g = f ≫ g
             rw [← Category.assoc,
               show D.iso.hom ≫ D.realization.cone.pt.hom = f from
                 D.iso_hom_structureMorphism] }⟩

/-! ## 5. Base change -/

instance (g : Y' ⟶ Y) : PreservesLimits (Over.pullback (C := Scheme.{u}) g) :=
  (Over.mapPullbackAdj g).rightAdjoint_preservesLimits

/-- **Base change of a realization along an actual morphism of bases.**  The
functor `Over.pullback g` is an actual right adjoint, hence actually preserves
the actual limit cone; the base-changed tower is, by construction, the image of
the tower under that functor. -/
noncomputable def ProEtaleRealization.baseChange {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T) (g : Y' ⟶ Y) :
    ProEtaleRealization (T.baseChange g) where
  cone := (Over.pullback g).mapCone R.cone
  isLimit := isLimitOfPreserves _ R.isLimit
  cover_surjective := by
    haveI := R.cover_surjective
    exact MorphismProperty.pullback_snd (P := @Surjective) _ _ R.cover_surjective
  cover_flat :=
    MorphismProperty.pullback_snd (P := @Flat) _ _ R.cover_flat

/-- **Vasiu pro-étale covers are stable under actual base change.**  Stated for
an arbitrary actual pullback square, so that the user's own pullback (for
instance `𝓜_{O_(v₂)} = 𝓜 ×_{Spec O_(v)} Spec O_(v₂)` of [GST §8.2.4]) can be
used directly. -/
theorem IsVasiuProEtaleCover.of_isPullback {X' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {p : X' ⟶ X} {g : Y' ⟶ Y} (sq : IsPullback p f' f g)
    (h : IsVasiuProEtaleCover f) : IsVasiuProEtaleCover f' := by
  obtain ⟨D⟩ := h
  -- Replace `f` by the actual limit structure morphism.
  have sq2 : IsPullback D.iso.hom f D.realization.structureMorphism (𝟙 Y) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [D.iso_hom_structureMorphism]
  have sq' : IsPullback (p ≫ D.iso.hom) f' D.realization.structureMorphism g := by
    have := sq.paste_horiz sq2
    simpa using! this
  refine ⟨{ tower := D.tower.baseChange g
            realization := D.realization.baseChange g
            iso := sq'.isoPullback
            iso_hom_structureMorphism := ?_ }⟩
  show sq'.isoPullback.hom ≫ Limits.pullback.snd _ _ = f'
  simp

/-! ## 6. Cofinal reindexing -/

/-- **A cofinal reindexing of a tower has the same realization.**  Va3 passes
freely to cofinal subsystems of the system of compact open subgroups; this is
the statement that legitimizes it, proved from actual cofinality (initiality of
the induced functor of index categories). -/
noncomputable def ProEtaleRealization.reindex {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T) {L : Type u} [Preorder L] [Nonempty L]
    [IsDirected L (· ≤ ·)] (e : L →o T.Level) (he : ∀ i : T.Level, ∃ l : L, i ≤ e l) :
    ProEtaleRealization (T.reindex e) where
  cone := Cone.whisker (T.reindexFunctor e) R.cone
  isLimit := by
    haveI := T.reindexFunctor_initial e he
    exact (Functor.Initial.isLimitWhiskerEquiv (T.reindexFunctor e) R.cone).symm R.isLimit
  cover_surjective := R.cover_surjective
  cover_flat := R.cover_flat

/-! ## 6b. The cover of a finite level (GST §8.2.3) -/

/-- The inclusion of the levels above `i₀`, as a monotone map. -/
def upperInclusion {T : FiniteEtaleTower Y} (i₀ : T.Level) :
    {j : T.Level // i₀ ≤ j} →o T.Level :=
  ⟨Subtype.val, fun _ _ h => h⟩

theorem upperInclusion_cofinal {T : FiniteEtaleTower Y} (i₀ : T.Level) (i : T.Level) :
    ∃ l : {j : T.Level // i₀ ≤ j}, i ≤ upperInclusion i₀ l := by
  obtain ⟨k, hk1, hk2⟩ := T.levelDirected.directed i i₀
  exact ⟨⟨k, hk2⟩, hk1⟩

/-- **A pro-étale cover is a pro-étale cover of each of its finite levels.**
This is the exact stability statement of [GST §8.2.3]: "`𝓝₁` is a pro-étale
cover of `𝓝` … we get that `𝓝₁` is a pro-étale cover of `𝓝₁/H₁^(p)`".

The system of levels above `i₀` is actually cofinal, so the *same* actual limit
realizes it; the surjectivity of the projection `X ⟶ X_{i₀}` (which does not
follow formally from surjectivity of `X ⟶ Y`) is the one honest hypothesis,
exactly as in the source, where it is obtained from the purity theorem. -/
noncomputable def ProEtaleRealization.above {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T) (i₀ : T.Level) (hsurj : Surjective (R.proj i₀))
    (hflat : Flat (R.proj i₀)) :
    ProEtaleRealization (T.above i₀) where
  cone :=
    { pt := Over.mk (R.proj i₀)
      π :=
        { app := fun j => Over.homMk (R.proj j.unop.1) (R.proj_transition j.unop.2)
          naturality := by
            intro j k g
            ext
            dsimp
            rw [Category.id_comp]
            exact (R.proj_transition (leOfHom g.unop)).symm } }
  isLimit := by
    refine isLimitOfReflects (Over.forget (T.obj i₀)) ?_
    have hR := (R.reindex (upperInclusion i₀) (upperInclusion_cofinal i₀)).isLimit
    have h2 := isLimitOfPreserves (Over.forget Y) hR
    refine IsLimit.ofIsoLimit h2 (Cones.ext (Iso.refl _) ?_)
    intro j
    simp [ProEtaleRealization.reindex, ProEtaleRealization.proj,
      FiniteEtaleTower.reindexFunctor, upperInclusion]
  cover_surjective := hsurj
  cover_flat := hflat

/-- **The projection of a Vasiu pro-étale cover onto a finite level is again a
Vasiu pro-étale cover** (GST §8.2.3), given the actual surjectivity of that
projection. -/
theorem isVasiuProEtaleCover_proj {T : FiniteEtaleTower Y} (R : ProEtaleRealization T)
    (i₀ : T.Level) (hsurj : Surjective (R.proj i₀)) (hflat : Flat (R.proj i₀)) :
    IsVasiuProEtaleCover (R.proj i₀) :=
  ⟨{ tower := T.above i₀
     realization := R.above i₀ hsurj hflat
     iso := Iso.refl _
     iso_hom_structureMorphism := Category.id_comp _ }⟩

/-! ## 7. The affine case: the limit is actually constructed -/

/-- If a diagram of rings has a limit in `CommRingCatᵒᵖ` — equivalently, a
colimit of rings — then its `Spec` has an actual limit, since `Spec` is an
actual right adjoint.  This is the affine instance of "the pro-étale cover
exists as a scheme". -/
theorem hasLimit_spec_comp {J : Type u} [SmallCategory J] (D : J ⥤ CommRingCat.{u}ᵒᵖ)
    [HasLimit D] : HasLimit (D ⋙ Scheme.Spec) :=
  ⟨⟨⟨_, isLimitOfPreserves Scheme.Spec (limit.isLimit D)⟩⟩⟩

/-- **The affine case of the tower is effective**: a tower all of whose levels
are actual affine schemes has an actual limit of schemes, namely the actual
`Spec` of the actual colimit of the coordinate rings. -/
theorem hasLimit_diagram_of_affine (T : FiniteEtaleTower Y)
    [∀ i, IsAffine (T.obj i)] : HasLimit T.diagram := by
  have iso : T.diagram ≅ (T.diagram ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec := by
    refine NatIso.ofComponents (fun i => (T.obj i.unop).isoSpec) ?_
    intro i j f
    exact (T.obj i.unop).toSpecΓ_naturality (T.diagram.map f)
  haveI : HasLimit ((T.diagram ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec) :=
    hasLimit_spec_comp _
  exact hasLimit_of_iso iso.symm

/-- The diagram of `Y`-schemes underlying a tower is, after forgetting the base,
the actual diagram of schemes of the tower. -/
theorem overDiagram_comp_forget (T : FiniteEtaleTower Y) :
    T.overDiagram ⋙ Over.forget Y = T.diagram := rfl

/-- The limit of a tower in the category of `Y`-schemes exists as soon as the
limit of the underlying diagram of schemes exists: `Over.forget` actually
creates connected limits, and the index category of a tower is actually
connected. -/
theorem hasLimit_overDiagram_of_hasLimit_diagram (T : FiniteEtaleTower Y)
    (h : HasLimit T.diagram) : HasLimit T.overDiagram := by
  haveI : HasLimit (T.overDiagram ⋙ Over.forget Y) := by
    rw [overDiagram_comp_forget]; exact h
  exact hasLimit_of_created T.overDiagram (Over.forget Y)

/-- **The affine case of the realization is effective.**  For a tower of actual
affine schemes the inverse limit is actually constructed (it is the `Spec` of
the colimit of the coordinate rings).  The surjectivity and flatness inputs
here are theorems: `ProEtale.FiniteEtaleTower.limit_hom_surjective` and
`ProEtale.FiniteEtaleTower.limit_hom_flat`, packaged as
`ProEtale.affineRealizationOfAffine`
(`RequestProject.Conditional.AffineTowerLimitFaithfullyFlat`). -/
noncomputable def affineRealization (T : FiniteEtaleTower Y) [∀ i, IsAffine (T.obj i)]
    (hsurj : ∀ c : Cone T.overDiagram, IsLimit c → Surjective c.pt.hom)
    (hflat : ∀ c : Cone T.overDiagram, IsLimit c → Flat c.pt.hom) :
    ProEtaleRealization T :=
  haveI := hasLimit_overDiagram_of_hasLimit_diagram T (hasLimit_diagram_of_affine T)
  { cone := limit.cone T.overDiagram
    isLimit := limit.isLimit _
    cover_surjective := hsurj _ (limit.isLimit _)
    cover_flat := hflat _ (limit.isLimit _) }

/-! ## 8. Nontriviality -/

/-- **The realization of a constant tower**: the limit of a constant diagram
over a connected index category is the object itself. -/
noncomputable def constRealization (L : Type u) [Preorder L] [Nonempty L]
    [IsDirected L (· ≤ ·)] (f : X ⟶ Y) (hf : Etale f) (hf' : Surjective f) :
    ProEtaleRealization (FiniteEtaleTower.constTower L f hf hf') where
  cone := constCone Lᵒᵖ (Over.mk f)
  isLimit := isLimitConstCone _ _
  cover_surjective := hf'
  cover_flat := by
    haveI : Etale f := hf
    exact (inferInstance : Flat f)

/-- **An inhabited example with an actually infinite, actually directed set of
levels**: `Spec ℤ` is a Vasiu pro-étale cover of itself along the `ℕ`-indexed
tower.  (The realization is an actual limit cone over an actual infinite
cofiltered index category, not a one-object degenerate case.) -/
theorem isVasiuProEtaleCover_specZ_natTower :
    IsVasiuProEtaleCover (𝟙 (Spec (CommRingCat.of ℤ))) :=
  ⟨{ tower := FiniteEtaleTower.constTower ℕ (𝟙 _) inferInstance inferInstance
     realization := constRealization _ _ inferInstance inferInstance
     iso := Iso.refl _
     iso_hom_structureMorphism := Category.id_comp _ }⟩

/-- **Inhabited**: the identity of `Spec ℤ` is an actual Vasiu pro-étale
cover. -/
theorem isVasiuProEtaleCover_specZ_id :
    IsVasiuProEtaleCover (𝟙 (Spec (CommRingCat.of ℤ))) :=
  isVasiuProEtaleCover_id _

/-- **A morphism that provably cannot carry the structure.**  The actual
morphism from the actual empty scheme to `Spec ℤ` is not a Vasiu pro-étale
cover, because a Vasiu pro-étale cover is actually surjective and `Spec ℤ` is
actually nonempty.  So `IsVasiuProEtaleCover` is *not* the trivially true
predicate. -/
theorem not_isVasiuProEtaleCover_emptyTo :
    ¬ IsVasiuProEtaleCover (Scheme.emptyTo (Spec (CommRingCat.of ℤ))) := by
  intro h
  have hs := h.surjective
  have : Function.Surjective (Scheme.emptyTo (Spec (CommRingCat.of ℤ))).base := hs.surj
  obtain ⟨x, -⟩ := this (Classical.arbitrary _)
  exact x.elim

end ProEtale
end VasiuICM

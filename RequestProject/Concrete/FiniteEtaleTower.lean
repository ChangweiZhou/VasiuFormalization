import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Finite-level étale towers of schemes (the carrier of Vasiu's pro-étale covers)

## The source clause

Vasiu and Garuti–Stroh–Trihan (`GST_src/ST.tex`, `Va3_src/Va3_2003.tex`) use the
phrase *pro-étale cover* throughout, and every time they use it they mean an
inverse system of **finite-level étale covers**:

* [GST, `ST.tex` §8.2.3, proof] — "Let `H^(p)` be a compact, open subgroup of
  `G_ℚ(𝔸_f^(p))` such that `𝓝` is a pro-étale cover of `𝓝/H^(p)` and the
  `O_(v)`-scheme `𝓝/H^(p)` is of finite type";  "`𝓝₁/H₁^(p)` is an étale cover
  of `𝓝/H^(p)`";  "if `H₁'^(p)` is a compact open subgroup of `H₁^(p)`, then
  the natural **epimorphism** `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an **étale cover**".
  So: the levels are indexed by the compact open subgroups (a directed set
  under inclusion), each level maps to the base by an étale *cover*
  (= surjective étale morphism), and the transition morphisms between levels
  are étale covers as well.
* [Va3, 2.11] — "`H` is called smooth for `(G,X)` if it is compact and if
  `Sh(G,X)` is a pro-étale cover of `Sh_H(G,X)`", and [Va3, 2.9, Warning] the
  morphism in question "as a morphism is not finite, being just **pro-finite**".
* [Va3, 3.2.2 4) C)] — the proof of the pro-étale statement proceeds by
  "there is an étale cover `q₂ : Y₂ → Y` … such that `q` **factors through**
  `q₂`", i.e. the pro-étale cover is exhausted by its finite levels.
* [Va3, 3.2.2 1)] — "for any **projective limit** `Z` of smooth schemes of
  finite type over `O` having **étale transition** `O`-morphisms …", and
  [Va3, 3.2.14 area, line 2144] "`𝓜₁/H_i` is a projective limit of schemes of
  the form `𝓜₁/T` with `T` an open subgroup of `K₀`".

This file formalizes exactly that carrier: a **directed** family of actual
`AlgebraicGeometry.Scheme`s over an actual base scheme `Y`, whose structure
morphisms are actually `AlgebraicGeometry.Etale` and actually
`AlgebraicGeometry.Surjective`, together with actual transition morphisms which
are actual surjections and satisfy actual functoriality equalities.  No
predicate is left to the caller.

The realization of such a tower as an actual inverse limit scheme, and the
resulting notion of a *Vasiu pro-étale cover*, are in
`RequestProject/Conditional/VasiuProEtaleCover.lean`.

## Contents

* `VasiuICM.ProEtale.FiniteEtaleTower` — the actual tower;
* `FiniteEtaleTower.transition_etale` — étaleness of the transitions is
  *derived* (cancellation of étale morphisms), not assumed;
* `FiniteEtaleTower.diagram`, `FiniteEtaleTower.overDiagram` — the actual
  cofiltered diagram of schemes, resp. of `Y`-schemes, that the tower is;
* `FiniteEtaleTower.ofCover` — a single étale surjection is a one-stage tower;
* `FiniteEtaleTower.baseChange` — actual pullback of a tower along an actual
  morphism `Y' ⟶ Y`;
* `FiniteEtaleTower.postcompose` — an étale cover of the base is absorbed into
  the tower (GST §8.2.3: `𝓝₁ → 𝓝₁/H₁^(p) → 𝓝/H^(p)`);
* `FiniteEtaleTower.reindex` — reindexing along a monotone map, with the
  finality statement for cofinal reindexings.
-/

namespace VasiuICM
namespace ProEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- **A finite-level étale tower over a base scheme `Y`** — the actual carrier
of the pro-étale covers of [GST §8.2.3] and [Va3 2.11, 3.2.2 4)].

The levels are the compact open subgroups `H^(p)` of the source, ordered so
that `i ≤ j` means "level `j` is finer than level `i`" (smaller subgroup);
`obj i` is the finite-level quotient, `toBase i` is the actual étale cover of
the base, and `transition h : obj j ⟶ obj i` is the actual étale cover between
two levels.  Étaleness is Mathlib's actual `AlgebraicGeometry.Etale` and
surjectivity is Mathlib's actual `AlgebraicGeometry.Surjective`. -/
structure FiniteEtaleTower (Y : Scheme.{u}) where
  /-- The index set of the levels (the compact open subgroups of the source). -/
  Level : Type u
  /-- Levels are ordered by refinement. -/
  levelPreorder : Preorder Level
  /-- There is at least one level. -/
  levelNonempty : Nonempty Level
  /-- Any two levels are refined by a common one — the source's cofiltered
  system of compact open subgroups. -/
  levelDirected : @IsDirected Level levelPreorder.le
  /-- The actual finite-level scheme. -/
  obj : Level → Scheme.{u}
  /-- The actual morphism to the base. -/
  toBase : ∀ i, obj i ⟶ Y
  /-- Each level is an actually **étale** scheme over the base. -/
  toBase_etale : ∀ i, Etale (toBase i)
  /-- Each level is an actual **cover**: the morphism to the base is actually
  surjective. -/
  toBase_surjective : ∀ i, Surjective (toBase i)
  /-- The actual transition morphism from a finer to a coarser level. -/
  transition : ∀ {i j : Level}, levelPreorder.le i j → (obj j ⟶ obj i)
  /-- The transitions are actual epimorphisms (GST §8.2.3: "the natural
  epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale cover"). -/
  transition_surjective : ∀ {i j : Level} (h : levelPreorder.le i j),
    Surjective (transition h)
  /-- The transitions are actual morphisms over the base. -/
  transition_over : ∀ {i j : Level} (h : levelPreorder.le i j),
    transition h ≫ toBase i = toBase j
  /-- Functoriality: the transition along `i ≤ i` is the actual identity. -/
  transition_id : ∀ i : Level, transition (levelPreorder.le_refl i) = 𝟙 (obj i)
  /-- Functoriality: transitions actually compose. -/
  transition_comp : ∀ {i j k : Level} (hij : levelPreorder.le i j)
    (hjk : levelPreorder.le j k),
    transition hjk ≫ transition hij = transition (levelPreorder.le_trans _ _ _ hij hjk)

attribute [instance] FiniteEtaleTower.levelPreorder FiniteEtaleTower.levelNonempty

instance (Y : Scheme.{u}) (T : FiniteEtaleTower Y) : IsDirected T.Level (· ≤ ·) :=
  T.levelDirected

namespace FiniteEtaleTower

variable {Y Y' : Scheme.{u}} (T : FiniteEtaleTower Y)

instance (i : T.Level) : Etale (T.toBase i) := T.toBase_etale i
instance (i : T.Level) : Surjective (T.toBase i) := T.toBase_surjective i
instance {i j : T.Level} (h : i ≤ j) : Surjective (T.transition h) :=
  T.transition_surjective h

/-- **The transitions of a finite-level étale tower are actually étale.**  This
is *derived*, not assumed: `transition h ≫ toBase i = toBase j` with both
`toBase` morphisms étale, together with Mathlib's cancellation property for
étale morphisms.  (GST §8.2.3 asserts the same for the maps
`𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)`.) -/
instance transition_etale {i j : T.Level} (h : i ≤ j) : Etale (T.transition h) :=
  MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) (T.transition h) (T.toBase i)
    (T.toBase_etale i) (by rw [T.transition_over h]; exact T.toBase_etale j)

/-- A composite of two transitions is again a transition, hence actually étale
and actually surjective. -/
theorem transition_trans {i j k : T.Level} (hij : i ≤ j) (hjk : j ≤ k) :
    Etale (T.transition hjk ≫ T.transition hij) ∧
      Surjective (T.transition hjk ≫ T.transition hij) := by
  rw [T.transition_comp hij hjk]
  exact ⟨inferInstance, inferInstance⟩

/-- The actual cofiltered diagram of schemes underlying a tower: the index
category is the opposite of the directed set of levels. -/
@[simps]
def diagram : T.Levelᵒᵖ ⥤ Scheme.{u} where
  obj i := T.obj i.unop
  map f := T.transition (leOfHom f.unop)
  map_id i := T.transition_id i.unop
  map_comp f g := (T.transition_comp (leOfHom g.unop) (leOfHom f.unop)).symm

/-- The actual cofiltered diagram of `Y`-schemes underlying a tower: the same
diagram, remembering the actual structure morphisms to the base. -/
@[simps]
def overDiagram : T.Levelᵒᵖ ⥤ Over Y where
  obj i := Over.mk (T.toBase i.unop)
  map f := Over.homMk (T.transition (leOfHom f.unop)) (T.transition_over _)
  map_id i := by ext; simpa using! T.transition_id i.unop
  map_comp f g := by
    ext
    simpa using! (T.transition_comp (leOfHom g.unop) (leOfHom f.unop)).symm

/-- The index category of a tower is actually cofiltered, hence connected —
this is what makes limits of `Y`-schemes over it computable from limits of
schemes. -/
instance : IsCofiltered T.Levelᵒᵖ := inferInstance

instance : IsConnected T.Levelᵒᵖ := IsCofiltered.isConnected _

/-! ## One-stage towers -/

/-- **A single actual étale cover is a one-stage tower.**  This is the source's
degenerate case: an étale cover is in particular pro-étale (GST §8.2.3 uses it
for `𝓝₁/H₁^(p) → 𝓝/H^(p)`). -/
@[simps]
noncomputable def ofCover {X : Scheme.{u}} (f : X ⟶ Y) (hf : Etale f) (hf' : Surjective f) :
    FiniteEtaleTower Y where
  Level := PUnit.{u + 1}
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj _ := X
  toBase _ := f
  toBase_etale _ := hf
  toBase_surjective _ := hf'
  transition _ := 𝟙 X
  transition_surjective _ := inferInstance
  transition_over _ := Category.id_comp _
  transition_id _ := rfl
  transition_comp _ _ := Category.id_comp _

/-- **The constant tower on an actual étale cover**, indexed by an arbitrary
directed set of levels: all levels are the same scheme and all transitions are
the actual identity.  (Va3 uses such constant subsystems when a cofinal family
of compact open subgroups already acts trivially.) -/
@[simps]
noncomputable def constTower (L : Type u) [Preorder L] [Nonempty L] [IsDirected L (· ≤ ·)]
    {X : Scheme.{u}} (f : X ⟶ Y) (hf : Etale f) (hf' : Surjective f) :
    FiniteEtaleTower Y where
  Level := L
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj _ := X
  toBase _ := f
  toBase_etale _ := hf
  toBase_surjective _ := hf'
  transition _ := 𝟙 X
  transition_surjective _ := inferInstance
  transition_over _ := Category.id_comp _
  transition_id _ := rfl
  transition_comp _ _ := Category.id_comp _

/-- The overdiagram of a constant tower is the actual constant diagram. -/
theorem constTower_overDiagram (L : Type u) [Preorder L] [Nonempty L]
    [IsDirected L (· ≤ ·)] {X : Scheme.{u}} (f : X ⟶ Y) (hf : Etale f)
    (hf' : Surjective f) :
    (constTower L f hf hf').overDiagram = (Functor.const Lᵒᵖ).obj (Over.mk f) := by
  refine CategoryTheory.Functor.ext (fun i => rfl) ?_
  intro i j g
  ext
  simp [overDiagram]

/-- The identity of a scheme, viewed as a one-stage tower. -/
noncomputable def id (Y : Scheme.{u}) : FiniteEtaleTower Y :=
  ofCover (𝟙 Y) inferInstance inferInstance

/-! ## Base change -/

/-- **Base change of a tower along an actual morphism `g : Y' ⟶ Y`**: every
level is replaced by the actual `Limits.pullback`, the structure morphisms by
the actual second projections (étale and surjective, since both classes are
actually stable under base change in Mathlib), and the transitions by the
actual induced morphisms of pullbacks. -/
noncomputable def baseChange (g : Y' ⟶ Y) : FiniteEtaleTower Y' where
  Level := T.Level
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj i := Limits.pullback (T.toBase i) g
  toBase i := Limits.pullback.snd (T.toBase i) g
  toBase_etale i := MorphismProperty.pullback_snd (P := @Etale) _ _ (T.toBase_etale i)
  toBase_surjective i :=
    MorphismProperty.pullback_snd (P := @Surjective) _ _ (T.toBase_surjective i)
  transition {i j} h :=
    Limits.pullback.lift (Limits.pullback.fst (T.toBase j) g ≫ T.transition h)
      (Limits.pullback.snd (T.toBase j) g)
      (by rw [Category.assoc, T.transition_over h, Limits.pullback.condition])
  transition_surjective {i j} h := by
    have : (Limits.pullback.lift (Limits.pullback.fst (T.toBase j) g ≫ T.transition h)
        (Limits.pullback.snd (T.toBase j) g)
        (by rw [Category.assoc, T.transition_over h, Limits.pullback.condition])) =
        Limits.pullback.map (T.toBase j) g (T.toBase i) g (T.transition h) (𝟙 Y') (𝟙 Y)
          (by simp [T.transition_over h]) (by simp) := by
      apply Limits.pullback.hom_ext <;> simp
    rw [this]
    exact MorphismProperty.pullback_map (P := @Surjective) (T.transition_surjective h)
      inferInstance (T.transition_over h).symm (Category.id_comp g).symm
  transition_over _ := by simp
  transition_id i := by apply Limits.pullback.hom_ext <;> simp [T.transition_id]
  transition_comp hij hjk := by
    apply Limits.pullback.hom_ext <;> simp [← T.transition_comp hij hjk]

/-! ## Absorbing an étale cover of the base -/

/-- **Composition with an actual étale cover of the base.**  If every level of
`T` is an étale cover of `Y` and `g : Y ⟶ Z` is itself an actual étale cover,
then the same schemes form a tower over `Z`.  This is GST §8.2.3's
`𝓝₁ → 𝓝₁/H₁^(p) → 𝓝/H^(p)` step, where the second morphism is an étale
cover. -/
noncomputable def postcompose {Z : Scheme.{u}} (g : Y ⟶ Z) (hg : Etale g)
    (hg' : Surjective g) : FiniteEtaleTower Z where
  Level := T.Level
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj := T.obj
  toBase i := T.toBase i ≫ g
  toBase_etale i := by haveI := T.toBase_etale i; haveI := hg; infer_instance
  toBase_surjective i := by haveI := T.toBase_surjective i; haveI := hg'; infer_instance
  transition := T.transition
  transition_surjective := T.transition_surjective
  transition_over h := by rw [← Category.assoc, T.transition_over h]
  transition_id := T.transition_id
  transition_comp := T.transition_comp

/-! ## The tower above a fixed level -/

/-- **The tower of all levels finer than a fixed level `i₀`, viewed as a tower
over the level `X_{i₀}` itself.**  This is the carrier of GST §8.2.3's
statement that "`𝓝₁` is a pro-étale cover of `𝓝₁/H₁^(p)`": the same system of
finite levels, read over the chosen finite level rather than over the original
base. -/
instance upperLevelNonempty (i₀ : T.Level) : Nonempty {j : T.Level // i₀ ≤ j} :=
  ⟨⟨i₀, le_refl i₀⟩⟩

instance upperLevelDirected (i₀ : T.Level) :
    IsDirected {j : T.Level // i₀ ≤ j} (· ≤ ·) :=
  ⟨fun a b => by
    obtain ⟨k, hk1, hk2⟩ := T.levelDirected.directed a.1 b.1
    exact ⟨⟨k, a.2.trans hk1⟩, hk1, hk2⟩⟩

noncomputable def above (i₀ : T.Level) : FiniteEtaleTower (T.obj i₀) where
  Level := {j : T.Level // i₀ ≤ j}
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj j := T.obj j.1
  toBase j := T.transition j.2
  toBase_etale _ := inferInstance
  toBase_surjective j := T.transition_surjective j.2
  transition h := T.transition h
  transition_surjective h := T.transition_surjective h
  transition_over _ := T.transition_comp _ _
  transition_id j := T.transition_id j.1
  transition_comp _ _ := T.transition_comp _ _

/-- The transitions of the tower above a level are the transitions of the
original tower. -/
@[simp]
theorem above_transition (i₀ : T.Level) {a b : {j : T.Level // i₀ ≤ j}} (h : a ≤ b) :
    (T.above i₀).transition h = T.transition h := rfl

/-! ## Reindexing -/

/-- **Reindexing a tower along a monotone map of level sets.**  The reindexed
tower has the same schemes, structure morphisms and transitions, read off along
`e`; directedness of the new index set is a hypothesis. -/
noncomputable def reindex {L : Type u} [Preorder L] [Nonempty L] [IsDirected L (· ≤ ·)]
    (e : L →o T.Level) : FiniteEtaleTower Y where
  Level := L
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj i := T.obj (e i)
  toBase i := T.toBase (e i)
  toBase_etale _ := T.toBase_etale _
  toBase_surjective _ := T.toBase_surjective _
  transition h := T.transition (e.monotone h)
  transition_surjective _ := T.transition_surjective _
  transition_over _ := T.transition_over _
  transition_id _ := T.transition_id _
  transition_comp _ _ := T.transition_comp _ _

/-- The functor between index categories induced by a monotone reindexing. -/
def reindexFunctor {L : Type u} [Preorder L] [Nonempty L] [IsDirected L (· ≤ ·)]
    (e : L →o T.Level) : Lᵒᵖ ⥤ T.Levelᵒᵖ :=
  (e.monotone.functor).op

/-- **A cofinal reindexing is an initial functor of index categories.**  (Va3
uses cofinal subsystems of the system of compact open subgroups freely; this is
the statement that makes such a passage legitimate.) -/
theorem reindexFunctor_initial {L : Type u} [Preorder L] [Nonempty L]
    [IsDirected L (· ≤ ·)] (e : L →o T.Level)
    (he : ∀ i : T.Level, ∃ l : L, i ≤ e l) :
    (T.reindexFunctor e).Initial := by
  have hfinal : (e.monotone.functor).Final := by
    refine Functor.final_of_exists_of_isFiltered _ (fun d => ?_) (fun {_ _} s s' => ?_)
    · obtain ⟨l, hl⟩ := he d
      exact ⟨l, ⟨homOfLE hl⟩⟩
    · exact ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  exact Functor.initial_op_of_final _

/-- Reindexing does not change the underlying diagram: the diagram of the
reindexed tower is the reindexed diagram. -/
theorem reindex_overDiagram {L : Type u} [Preorder L] [Nonempty L]
    [IsDirected L (· ≤ ·)] (e : L →o T.Level) :
    (T.reindex e).overDiagram = T.reindexFunctor e ⋙ T.overDiagram := rfl

end FiniteEtaleTower

end ProEtale
end VasiuICM

import RequestProject.Conditional.VasiuProEtaleCover
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Pro-étale presentations with finite transition morphisms

`FiniteEtaleTower` and `VasiuProEtaleCoverData` retain their existing weak
interfaces: their maps to the base are étale covers, and their transition
morphisms are étale covers. Those interfaces alone do not assert that a
transition is finite.

This module retains a particular actual presentation and adds Mathlib's
`IsFinite` for its actual transition morphisms. No finiteness is required of
the maps from the levels to the base. In particular, an arbitrary étale cover
has such a presentation by the constant tower, whose transitions are identities.

The refinement is geometric data about the chosen tower. It contains no
normalization, extension-property, or smoothness conclusion. Forgetting it
recovers the existing weak pro-étale cover. Base change retains the actual
pullback tower; finiteness of its transitions follows from stability under
base change, rather than from choosing another presentation.
-/

namespace VasiuICM
namespace ProEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {X X' Y Y' Z : Scheme.{u}}

namespace FiniteEtaleTower

/-- A finite transition remains finite in the actual base-changed tower.
The transition in `baseChange` is precisely the induced pullback morphism. -/
theorem transition_isFinite_baseChange (T : FiniteEtaleTower Y) (g : Y' ⟶ Y)
    {i j : T.Level} (h : i ≤ j) (hf : IsFinite (T.transition h)) :
    IsFinite ((T.baseChange g).transition h) := by
  change IsFinite (Limits.pullback.lift
    (Limits.pullback.fst (T.toBase j) g ≫ T.transition h)
    (Limits.pullback.snd (T.toBase j) g)
    (by rw [Category.assoc, T.transition_over h, Limits.pullback.condition]))
  exact MorphismProperty.pullbackLift_fst_snd (P := @IsFinite) g
    (T.transition_over h).symm hf

end FiniteEtaleTower

/-- An actual pro-étale presentation whose actual transition morphisms are
finite. The underlying tower and its actual limit realization are retained.
The level-to-base morphisms need only be étale covers. -/
structure FiniteTransitionProEtaleCoverData (f : X ⟶ Y)
    extends VasiuProEtaleCoverData f where
  /-- Finiteness of every actual transition of the retained presentation. -/
  transition_finite : ∀ {i j : tower.Level} (h : i ≤ j),
    IsFinite (tower.transition h)

namespace FiniteTransitionProEtaleCoverData

variable {f : X ⟶ Y}

/-- Forgetting transition finiteness gives the existing weak pro-étale cover. -/
theorem proEtale (D : FiniteTransitionProEtaleCoverData f) :
    IsVasiuProEtaleCover f :=
  ⟨D.toVasiuProEtaleCoverData⟩

/-- The retained presentation is faithfully flat on its flat side. -/
theorem flat (D : FiniteTransitionProEtaleCoverData f) : Flat f :=
  D.toVasiuProEtaleCoverData.flat

/-- The retained presentation is faithfully flat on its surjective side. -/
theorem surjective (D : FiniteTransitionProEtaleCoverData f) : Surjective f :=
  D.toVasiuProEtaleCoverData.surjective

/-- Retain an explicit realization of an explicit tower, with finiteness
proved for its transitions. No choice of a weak existential witness occurs. -/
noncomputable def ofRealization {T : FiniteEtaleTower Y}
    (R : ProEtaleRealization T)
    (hf : ∀ {i j : T.Level} (h : i ≤ j), IsFinite (T.transition h)) :
    FiniteTransitionProEtaleCoverData R.structureMorphism where
  tower := T
  realization := R
  iso := Iso.refl _
  iso_hom_structureMorphism := Category.id_comp _
  transition_finite := hf

/-- An arbitrary étale surjection has a one-stage presentation with finite
transitions: every transition is the identity, even when the cover is not finite. -/
noncomputable def ofCover (f : X ⟶ Y) (hf : Etale f) (hs : Surjective f) :
    FiniteTransitionProEtaleCoverData f where
  tower := FiniteEtaleTower.ofCover f hf hs
  realization := ofCoverRealization f hf hs
  iso := Iso.refl X
  iso_hom_structureMorphism := Category.id_comp _
  transition_finite := by
    intro i j h
    change IsFinite (𝟙 X)
    infer_instance

/-- The identity has its actual one-stage identity presentation. -/
noncomputable def id (Y : Scheme.{u}) :
    FiniteTransitionProEtaleCoverData (𝟙 Y) :=
  ofCover (𝟙 Y) inferInstance inferInstance

/-- An arbitrary directed constant tower on an étale cover has finite
transitions, because its actual transitions are identities. -/
noncomputable def constCover (L : Type u) [Preorder L] [Nonempty L]
    [IsDirected L (· ≤ ·)] (f : X ⟶ Y) (hf : Etale f) (hs : Surjective f) :
    FiniteTransitionProEtaleCoverData f where
  tower := FiniteEtaleTower.constTower L f hf hs
  realization := constRealization L f hf hs
  iso := Iso.refl X
  iso_hom_structureMorphism := Category.id_comp _
  transition_finite := by
    intro i j h
    change IsFinite (𝟙 X)
    infer_instance

/-- Transport the source along an actual isomorphism, retaining every level
and transition of the original presentation. -/
noncomputable def ofIso (D : FiniteTransitionProEtaleCoverData f) (e : X' ≅ X) :
    FiniteTransitionProEtaleCoverData (e.hom ≫ f) where
  tower := D.tower
  realization := D.realization
  iso := e ≪≫ D.iso
  iso_hom_structureMorphism := by simp [D.iso_hom_structureMorphism]
  transition_finite := D.transition_finite

/-- Retain the actual pullback presentation for an arbitrary actual cartesian
square. Finiteness is proved for the pullbacks of the retained transitions. -/
noncomputable def of_isPullback (D : FiniteTransitionProEtaleCoverData f)
    {f' : X' ⟶ Y'} {p : X' ⟶ X} {g : Y' ⟶ Y}
    (sq : IsPullback p f' f g) : FiniteTransitionProEtaleCoverData f' := by
  have sq2 : IsPullback D.iso.hom f D.realization.structureMorphism (𝟙 Y) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [D.iso_hom_structureMorphism]
  have sq' : IsPullback (p ≫ D.iso.hom) f' D.realization.structureMorphism g := by
    have := sq.paste_horiz sq2
    simpa using! this
  refine
    { tower := D.tower.baseChange g
      realization := D.realization.baseChange g
      iso := sq'.isoPullback
      iso_hom_structureMorphism := ?_
      transition_finite := ?_ }
  · show sq'.isoPullback.hom ≫ Limits.pullback.snd _ _ = f'
    simp
  · intro i j h
    exact D.tower.transition_isFinite_baseChange g h (D.transition_finite h)

/-- The cartesian-square constructor retains exactly the pullback tower. -/
@[simp]
theorem of_isPullback_tower (D : FiniteTransitionProEtaleCoverData f)
    {f' : X' ⟶ Y'} {p : X' ⟶ X} {g : Y' ⟶ Y}
    (sq : IsPullback p f' f g) :
    (D.of_isPullback sq).tower = D.tower.baseChange g := rfl

/-- Base change to the chosen categorical pullback, with the actual
base-changed tower and actual pulled-back limit realization. -/
noncomputable def baseChange (D : FiniteTransitionProEtaleCoverData f) (g : Y' ⟶ Y) :
    FiniteTransitionProEtaleCoverData (Limits.pullback.snd f g) :=
  D.of_isPullback (IsPullback.of_hasPullback f g)

/-- The standard base-change constructor retains exactly the pullback tower. -/
@[simp]
theorem baseChange_tower (D : FiniteTransitionProEtaleCoverData f) (g : Y' ⟶ Y) :
    (D.baseChange g).tower = D.tower.baseChange g := rfl

/-- Absorb an arbitrary étale cover of the base. The actual transition maps
are unchanged, so their finiteness is unchanged. The cover of bases need not be finite. -/
noncomputable def postcompose (D : FiniteTransitionProEtaleCoverData f)
    (g : Y ⟶ Z) (hg : Etale g) (hs : Surjective g) :
    FiniteTransitionProEtaleCoverData (f ≫ g) where
  tower := D.tower.postcompose g hg hs
  realization := D.realization.postcompose g hg hs
  iso := D.iso
  iso_hom_structureMorphism := by
    show D.iso.hom ≫ D.realization.cone.pt.hom ≫ g = f ≫ g
    rw [← Category.assoc,
      show D.iso.hom ≫ D.realization.cone.pt.hom = f from
        D.iso_hom_structureMorphism]
  transition_finite := D.transition_finite

/-- A cofinal reindexing retains finite transitions, since each reindexed
transition is an actual transition in the original tower. -/
noncomputable def reindex (D : FiniteTransitionProEtaleCoverData f)
    {L : Type u} [Preorder L] [Nonempty L] [IsDirected L (· ≤ ·)]
    (e : L →o D.tower.Level) (he : ∀ i : D.tower.Level, ∃ l : L, i ≤ e l) :
    FiniteTransitionProEtaleCoverData f where
  tower := D.tower.reindex e
  realization := D.realization.reindex e he
  iso := D.iso
  iso_hom_structureMorphism := D.iso_hom_structureMorphism
  transition_finite := by
    intro i j h
    exact D.transition_finite (e.monotone h)

/-- The presentation over a chosen level retains its original transitions.
Surjectivity and flatness of the actual projection are required, as in the
weak `ProEtaleRealization.above` API. -/
noncomputable def above (D : FiniteTransitionProEtaleCoverData f) (i₀ : D.tower.Level)
    (hs : Surjective (D.realization.proj i₀)) (hf : Flat (D.realization.proj i₀)) :
    FiniteTransitionProEtaleCoverData (D.iso.hom ≫ D.realization.proj i₀) where
  tower := D.tower.above i₀
  realization := D.realization.above i₀ hs hf
  iso := D.iso
  iso_hom_structureMorphism := rfl
  transition_finite := by
    intro i j h
    exact D.transition_finite h

end FiniteTransitionProEtaleCoverData

end ProEtale
end VasiuICM

#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.ofCover
#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.of_isPullback
#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.baseChange
#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.postcompose

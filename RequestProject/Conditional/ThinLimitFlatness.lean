import RequestProject.Foundations.DirectedSystemFlatness
import RequestProject.Conditional.VasiuProEtaleCover
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flatness of the projections of a limit of affine schemes over a thin index

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.2 1), 3.2.3 2) — a pro-étale cover
is flat.

For a cofiltered **thin** diagram `F : J ⥤ Scheme` of affine schemes with an object `j₀` to
which every object maps and flat transition maps into `j₀`, the projection of a limit cone
to `j₀` is flat on global sections: the global sections of the limit are the directed union
of those of the stages (Mathlib's `exists_appTop_π_eq_of_isAffine_of_isLimit` and
`exists_appTop_map_eq_zero_of_isAffine_of_isLimit`), and a directed union of flat modules
is flat (`Module.Flat.of_directedSystem`).

Thinness makes the choice of transition maps irrelevant, which is what lets the stages be
indexed by a directed preorder.  It holds for the index categories used in this project:
the opposite of a preorder of levels, and over-categories of it.

## Contents

* `Stage` — a thin category viewed as a directed preorder of stages.
* `flat_π_appTop_of_thin` — the projection to `j₀` is flat on global sections.
* `FiniteEtaleTower.flat_π_of_affineHom` — for a finite étale tower with affine transitions
  (no affineness of the levels), every limit projection is flat: restrict the limit over
  an affine open of the level (Mathlib's `isLimitOpensCone`), apply the thin theorem to the
  affine restricted diagram, and glue, flatness being local on the target.
* `FiniteEtaleTower.limit_hom_flat_of_affineHom` — the limit is flat over the base.
-/

noncomputable section

namespace VasiuICM
namespace ProEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The objects of a category, preordered by `a ≤ b ↔ Nonempty (b ⟶ a)` (a later stage maps
to an earlier one). -/
def Stage (J : Type u) : Type u := J

namespace Stage

variable {J : Type u} [SmallCategory J]

/-- The underlying object of a stage. -/
def obj (a : Stage J) : J := a

instance : Preorder (Stage J) where
  le a b := Nonempty (obj b ⟶ obj a)
  le_refl a := ⟨𝟙 _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.some ≫ h₁.some⟩

instance [IsCofiltered J] : IsDirected (Stage J) (· ≤ ·) :=
  ⟨fun a b => ⟨IsCofiltered.min (C := J) (obj a) (obj b),
    ⟨IsCofiltered.minToLeft (C := J) _ _⟩, ⟨IsCofiltered.minToRight (C := J) _ _⟩⟩⟩

instance [IsCofiltered J] : Nonempty (Stage J) :=
  ⟨(IsCofiltered.nonempty (C := J)).some⟩

end Stage

/-- **Flatness of a limit projection over a thin cofiltered diagram of affine schemes.**

If every object of the thin cofiltered category `J` maps to `j₀` and every such map is flat
on global sections, then so is the projection of a limit cone to `j₀`. -/
theorem flat_π_appTop_of_thin {J : Type u} [SmallCategory J] [IsCofiltered J]
    [Quiver.IsThin J] (F : J ⥤ Scheme.{u}) [∀ j, IsAffine (F.obj j)] (j₀ : J)
    (hterm : ∀ j : J, Nonempty (j ⟶ j₀))
    (hflat : ∀ {j : J} (f : j ⟶ j₀), (F.map f).appTop.hom.Flat)
    {c : Cone F} (hc : IsLimit c) : (c.π.app j₀).appTop.hom.Flat := by
  classical
  let R := Γ(F.obj j₀, ⊤)
  let π : ∀ j : J, c.pt ⟶ F.obj j := fun j => c.π.app j
  let A : Stage J → Type u := fun a => Γ(F.obj (Stage.obj a), ⊤)
  letI algA : ∀ a : Stage J, Algebra R (A a) := fun a =>
    (F.map (hterm (Stage.obj a)).some).appTop.hom.toAlgebra
  letI : Algebra R Γ(c.pt, ⊤) := (π j₀).appTop.hom.toAlgebra
  haveI : ∀ a : Stage J, Module.Flat R (A a) := fun a => hflat _
  have hw : ∀ {a b : J} (f : a ⟶ b) (s : Γ(F.obj b, ⊤)),
      (π a).appTop ((F.map f).appTop s) = (π b).appTop s := by
    intro a b f s
    have h : π a ≫ F.map f = π b := c.w f
    rw [← h, Scheme.Hom.comp_appTop]
    rfl
  have hcomp : ∀ {a b : J} (f : a ⟶ b) (s : Γ(F.obj j₀, ⊤)),
      (F.map f).appTop ((F.map (hterm b).some).appTop s) =
        (F.map (hterm a).some).appTop s := by
    intro a b f s
    have h : f ≫ (hterm b).some = (hterm a).some := Subsingleton.elim _ _
    rw [← h, F.map_comp, Scheme.Hom.comp_appTop]
    rfl
  let g : ∀ a : Stage J, A a →ₐ[R] Γ(c.pt, ⊤) := fun a =>
    { toRingHom := (π (Stage.obj a)).appTop.hom
      commutes' := fun r => hw _ r }
  let t : ∀ a b : Stage J, a ≤ b → A a →ₐ[R] A b := fun a b h =>
    { toRingHom := (F.map h.some).appTop.hom
      commutes' := fun r => hcomp h.some r }
  have hgt : ∀ a b (h : a ≤ b) (x : A a), g b (t a b h x) = g a x := fun a b h x =>
    hw h.some x
  have hrep : ∀ y : Γ(c.pt, ⊤), ∃ a, ∃ x : A a, g a x = y := by
    intro y
    obtain ⟨j, s, hs⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit F c hc y
    exact ⟨j, s, hs⟩
  have hker : ∀ a (x : A a), g a x = 0 → ∃ b, ∃ h : a ≤ b, t a b h x = 0 := by
    intro a x hx
    obtain ⟨k, f, hf⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit F c hc
      (Stage.obj a) x hx
    refine ⟨k, ⟨f⟩, ?_⟩
    change (F.map (⟨f⟩ : Nonempty (k ⟶ Stage.obj a)).some).appTop x = 0
    rw [Subsingleton.elim (⟨f⟩ : Nonempty (k ⟶ Stage.obj a)).some f]
    exact hf
  have key : Module.Flat R Γ(c.pt, ⊤) :=
    Module.Flat.of_directedSystem A (fun a => (g a).toLinearMap)
      (fun a b h => (t a b h).toLinearMap) hgt hrep hker
  exact key

namespace FiniteEtaleTower

open Opposite

variable {Y : Scheme.{u}} (T : FiniteEtaleTower Y)

/-- Over-categories of the (thin) index category of a tower are thin. -/
theorem isThin_over (X : T.Levelᵒᵖ) : Quiver.IsThin (Over X) := fun _ _ =>
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

/-- **Every limit projection of a finite étale tower with affine transitions is flat.**

Flatness is local on the target.  Over an affine open `U` of the level `i₀`, the preimages of
`U` in the finer levels are affine (the transitions are affine), their limit is the preimage
of `U` in the limit (`isLimitOpensCone`), and the restricted transitions are étale, hence
flat; the thin-diagram theorem `flat_π_appTop_of_thin` gives flatness of the restricted
projection. -/
theorem flat_π_of_affineHom (htaff : ∀ {i j : T.Level} (h : i ≤ j), IsAffineHom (T.transition h))
    {c : Cone T.diagram} (hc : IsLimit c) (i₀ : T.Level) : Flat (c.π.app (op i₀)) := by
  haveI : ∀ {i j : T.Levelᵒᵖ} (f : i ⟶ j), IsAffineHom (T.diagram.map f) := fun f =>
    htaff (leOfHom f.unop)
  haveI : Quiver.IsThin (Over (op i₀)) := T.isThin_over _
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat)
    (fun U : (T.obj i₀).affineOpens => (U : (T.obj i₀).Opens))
    (iSup_affineOpens_eq_top (T.obj i₀)) ?_
  rintro ⟨U, hU⟩
  let F := opensDiagram T.diagram (op i₀) U
  haveI : ∀ j, IsAffine (F.obj j) := fun j => hU.preimage (T.diagram.map j.hom)
  have hlim := isLimitOpensCone T.diagram c hc (op i₀) U
  let j₀ : Over (op i₀) := Over.mk (𝟙 _)
  have hterm : ∀ j : Over (op i₀), Nonempty (j ⟶ j₀) := fun j =>
    ⟨Over.homMk j.hom (by simp [j₀])⟩
  have hflat : ∀ {j : Over (op i₀)} (f : j ⟶ j₀), (F.map f).appTop.hom.Flat := by
    intro j f
    have hF : Flat (F.map f) := by
      haveI : Flat (T.diagram.map f.left) := by
        change Flat (T.transition (leOfHom f.left.unop))
        infer_instance
      exact IsZariskiLocalAtSource.resLE _ this
    exact (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp hF
  have key := flat_π_appTop_of_thin F j₀ hterm hflat hlim
  haveI : IsAffine (opensCone T.diagram c (op i₀) U).pt := Scheme.isAffine_of_isLimit _ hlim
  haveI : IsAffine (((Functor.const (Over (op i₀))).obj
      (opensCone T.diagram c (op i₀) U).pt).obj j₀) :=
    inferInstanceAs (IsAffine (opensCone T.diagram c (op i₀) U).pt)
  haveI : IsAffine (F.obj j₀) := inferInstance
  have hπ : Flat ((opensCone T.diagram c (op i₀) U).π.app j₀) :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr key
  have h1 : T.diagram.map (𝟙 (op i₀)) ⁻¹ᵁ U = U := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  simp only [opensCone_π_app] at hπ
  exact (Scheme.Hom.resLE_congr _ _ h1 rfl @Flat).mp hπ

/-- **The limit of a finite étale tower with affine transitions is flat over the base** —
no affineness of the levels is needed. -/
theorem limit_hom_flat_of_affineHom
    (htaff : ∀ {i j : T.Level} (h : i ≤ j), IsAffineHom (T.transition h))
    (c : Cone T.overDiagram) (hc : IsLimit c) : Flat c.pt.hom := by
  let i : T.Level := Classical.choice T.levelNonempty
  have hc' : IsLimit ((Over.forget Y).mapCone c) := isLimitOfPreserves (Over.forget Y) hc
  haveI : Flat (c.π.app (op i)).left := T.flat_π_of_affineHom htaff hc' i
  have hw : c.pt.hom = (c.π.app (op i)).left ≫ T.toBase i := (Over.w (c.π.app (op i))).symm
  rw [hw]
  infer_instance

end FiniteEtaleTower

end ProEtale
end VasiuICM

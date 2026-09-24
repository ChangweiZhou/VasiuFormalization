import RequestProject.Conditional.VasiuProEtaleCover
import RequestProject.Foundations.DirectedSystemFlatness
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The limit of an affine étale tower is faithfully flat over each level

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.2 1) and 3.2.3 2) (a pro-étale
cover is the projective limit of étale covers, and it is a *cover*: faithfully flat);
`GST_src/ST.tex`, §8.2.3.

Audit item 5 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`:
`ProEtale.affineRealization` and `AffineLevelTowerRealization.realizationBelow` took the
surjectivity and flatness of the limit structure morphism as hypotheses (`hsurj`, `hflat`)
for every limit cone.  Both are theorems.

## The argument

Let `T` be a finite étale tower over `Y` whose levels are affine, and `c` a limit cone.
Fix a level `i₀`.  The global sections of the limit are the filtered colimit of the global
sections of the levels above `i₀` (Mathlib, `exists_appTop_π_eq_of_isAffine_of_isLimit` and
`exists_appTop_map_eq_zero_of_isAffine_of_isLimit`).  Each transition `T.obj j ⟶ T.obj i₀`
is étale and surjective between affine schemes, hence faithfully flat on global sections
(`flat_and_surjective_iff_faithfullyFlat_of_isAffine`).  A directed union of faithfully flat
algebras is faithfully flat (`Module.FaithfullyFlat.of_directedSystem`), so the projection
`lim ⟶ T.obj i₀` is flat and surjective, and composing with the étale surjective
`T.toBase i₀` gives the claim for the structure morphism to `Y`.

## Contents

* `FiniteEtaleTower.faithfullyFlat_π_appTop` — the projection to a level is faithfully flat
  on global sections.
* `FiniteEtaleTower.flat_π`, `FiniteEtaleTower.surjective_π` — the scheme statements.
* `FiniteEtaleTower.limit_hom_flat`, `FiniteEtaleTower.limit_hom_surjective` — for any limit
  cone of `Y`-schemes, the structure morphism to `Y` is flat and surjective.
* `affineRealizationOfAffine` — `affineRealization` with no hypothesis beyond affineness.
-/

noncomputable section

namespace VasiuICM
namespace ProEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {Y : Scheme.{u}}

namespace FiniteEtaleTower

variable (T : FiniteEtaleTower Y)

/-- The levels at or above a fixed level `i₀` (directed and nonempty by
`FiniteEtaleTower.upperLevelDirected` and `FiniteEtaleTower.upperLevelNonempty`). -/
abbrev Above (i₀ : T.Level) : Type u := {j : T.Level // i₀ ≤ j}

/-- The cone condition, on global sections: the projection to a finer level followed by
the transition is the projection to the coarser level. -/
theorem π_appTop_transition {c : Cone T.diagram} {i j : T.Level} (h : i ≤ j)
    (s : Γ(T.obj i, ⊤)) :
    (c.π.app (op j)).appTop ((T.transition h).appTop s) = (c.π.app (op i)).appTop s := by
  have hw : c.π.app (op j) ≫ T.transition h = c.π.app (op i) := c.w (homOfLE h).op
  rw [← hw, Scheme.Hom.comp_appTop]
  rfl

/-- The transitions compose on global sections. -/
theorem transition_appTop_comp {i j k : T.Level} (hij : i ≤ j) (hjk : j ≤ k)
    (s : Γ(T.obj i, ⊤)) :
    (T.transition hjk).appTop ((T.transition hij).appTop s) =
      (T.transition (hij.trans hjk)).appTop s := by
  rw [← T.transition_comp hij hjk, Scheme.Hom.comp_appTop]
  rfl

variable [∀ i, IsAffine (T.obj i)]

instance (i : T.Levelᵒᵖ) : IsAffine (T.diagram.obj i) :=
  inferInstanceAs (IsAffine (T.obj i.unop))

/-- **The projection from the limit of an affine étale tower to any level is faithfully
flat on global sections.** -/
theorem faithfullyFlat_π_appTop {c : Cone T.diagram} (hc : IsLimit c) (i₀ : T.Level) :
    (c.π.app (op i₀)).appTop.hom.FaithfullyFlat := by
  classical
  let π : ∀ j : T.Level, c.pt ⟶ T.obj j := fun j => c.π.app (op j)
  let R := Γ(T.obj i₀, ⊤)
  let A : T.Above i₀ → Type u := fun j => Γ(T.obj j.1, ⊤)
  letI algA : ∀ j : T.Above i₀, Algebra R (A j) := fun j =>
    (T.transition j.2).appTop.hom.toAlgebra
  letI : Algebra R Γ(c.pt, ⊤) := (π i₀).appTop.hom.toAlgebra
  haveI hff : ∀ j : T.Above i₀, Module.FaithfullyFlat R (A j) := fun j =>
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (T.transition j.2)).1
      ⟨inferInstance, inferInstance⟩
  let g : ∀ j : T.Above i₀, A j →ₐ[R] Γ(c.pt, ⊤) := fun j =>
    { toRingHom := (π j.1).appTop.hom
      commutes' := fun r => T.π_appTop_transition j.2 r }
  let t : ∀ j k : T.Above i₀, j ≤ k → A j →ₐ[R] A k := fun j k h =>
    { toRingHom := (T.transition (show j.1 ≤ k.1 from h)).appTop.hom
      commutes' := fun r => T.transition_appTop_comp j.2 h r }
  have hgt : ∀ j k (h : j ≤ k) (a : A j), g k (t j k h a) = g j a := fun j k h a =>
    T.π_appTop_transition (show j.1 ≤ k.1 from h) a
  have hrep : ∀ b : Γ(c.pt, ⊤), ∃ j, ∃ a : A j, g j a = b := by
    intro b
    obtain ⟨k, s, hs⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit T.diagram c hc b
    obtain ⟨m, hm₀, hmk⟩ := T.levelDirected.directed i₀ k.unop
    refine ⟨⟨m, hm₀⟩, (T.transition hmk).appTop s, ?_⟩
    change (c.π.app (op m)).appTop ((T.transition hmk).appTop s) = b
    rw [T.π_appTop_transition hmk s]
    exact hs
  have hker : ∀ j (a : A j), g j a = 0 → ∃ k, ∃ h : j ≤ k, t j k h a = 0 := by
    intro j a ha
    obtain ⟨k, f, hf⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit T.diagram c hc
      (op j.1) a ha
    have hjk : j.1 ≤ k.unop := leOfHom f.unop
    exact ⟨⟨k.unop, j.2.trans hjk⟩, hjk, hf⟩
  have key : Module.FaithfullyFlat R Γ(c.pt, ⊤) :=
    Module.FaithfullyFlat.of_directedSystem A g t hgt hrep hker
  exact key

/-- The projection from the limit of an affine étale tower to any level is flat and
surjective. -/
theorem flat_and_surjective_π {c : Cone T.diagram} (hc : IsLimit c) (i : T.Level) :
    Flat (c.π.app (op i)) ∧ Surjective (c.π.app (op i)) := by
  haveI : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (X := c.pt) (Y := T.obj i)
    (c.π.app (op i))).2 (T.faithfullyFlat_π_appTop hc i)

/-- The underlying cone of schemes of a limit cone of `Y`-schemes is a limit cone. -/
noncomputable def isLimitForgetMapCone {c : Cone T.overDiagram} (hc : IsLimit c) :
    IsLimit ((Over.forget Y).mapCone c) := by
  haveI : HasLimit (T.overDiagram ⋙ Over.forget Y) := hasLimit_diagram_of_affine T
  haveI : PreservesLimit T.overDiagram (Over.forget Y) :=
    preservesLimit_of_createsLimit_and_hasLimit _ _
  exact isLimitOfPreserves (Over.forget Y) hc

omit [∀ i, IsAffine (T.obj i)] in
/-- The structure morphism of a limit of `Y`-schemes factors through any level. -/
theorem pt_hom_eq (c : Cone T.overDiagram) (i : T.Level) :
    c.pt.hom = (c.π.app (op i)).left ≫ T.toBase i :=
  (Over.w (c.π.app (op i))).symm

/-- **The limit of an affine étale tower is flat over the base** — no hypothesis. -/
theorem limit_hom_flat (c : Cone T.overDiagram) (hc : IsLimit c) : Flat c.pt.hom := by
  let i : T.Level := Classical.choice T.levelNonempty
  have h := (T.flat_and_surjective_π (T.isLimitForgetMapCone hc) i).1
  haveI : Flat (c.π.app (op i)).left := h
  rw [T.pt_hom_eq c i]
  infer_instance

/-- **The limit of an affine étale tower is surjective onto the base** — no hypothesis. -/
theorem limit_hom_surjective (c : Cone T.overDiagram) (hc : IsLimit c) :
    Surjective c.pt.hom := by
  let i : T.Level := Classical.choice T.levelNonempty
  have h := (T.flat_and_surjective_π (T.isLimitForgetMapCone hc) i).2
  haveI : Surjective (c.π.app (op i)).left := h
  rw [T.pt_hom_eq c i]
  infer_instance

end FiniteEtaleTower

/-- **The affine realization, with nothing assumed beyond affineness of the levels.**
Surjectivity and flatness of the limit are the theorems
`FiniteEtaleTower.limit_hom_surjective` and `FiniteEtaleTower.limit_hom_flat`. -/
noncomputable def affineRealizationOfAffine (T : FiniteEtaleTower Y)
    [∀ i, IsAffine (T.obj i)] : ProEtaleRealization T :=
  affineRealization T (T.limit_hom_surjective) (T.limit_hom_flat)

end ProEtale
end VasiuICM

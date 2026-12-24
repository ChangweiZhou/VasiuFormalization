import RequestProject.Conditional.FullPrimeToPHeckeICM
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Quasi-compactness of the full prime-to-`p` model, from its finite-level system

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2): "there is a compact open subgroup `H₀` of
  `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of compact open subgroups of
  `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a **finite** étale morphism
  between smooth schemes of **finite type** over `O`", together with the
  projective-limit half `𝓜 = lim_{H^p} 𝓜/H^p` of the same clause.
* `Vasiu_integral_models_streamlined.tex`, §3: the same clause.

## What is proved here

Va3 6.2.3 (through the modular production path) needs the ambient integral
canonical model to be quasi-compact over its arithmetic base.  For the **full**
prime-to-`p` object `𝓜` this is *not* an extra hypothesis: it is a consequence
of the two halves of [Va3, 3.2.3 2)] already carried by
`VasiuICM.FullHeckeICM.FullPrimeToPICM`:

* below the base level `H₀` each quotient `𝓜/H^p` is of finite type over
  `Spec O` (field `isSmoothTower`, clause `quasiCompact`), hence a quasi-compact
  space, and each transition `𝓜/H₂ ⟶ 𝓜/H₁` is finite, hence an affine
  morphism;
* `𝓜` is the projective limit of the whole system (field `isLimitOfLevels`),
  and the subsystem of levels below `H₀` is cofinal in it, because two compact
  open subgroups always contain a common compact open subgroup
  (`CompactOpenSubgroup.inf`).

An inverse limit of quasi-compact schemes along affine transition morphisms is
quasi-compact (`AlgebraicGeometry.Scheme.compactSpace_of_isLimit`, EGA IV 8 /
stacks 01Z2), so `𝓜` is a quasi-compact scheme and `𝓜 ⟶ Spec O` is a
quasi-compact morphism.

## Contents (no `sorry`, no new axioms)

* `FullPrimeToPICM.BelowBaseLevel` — the actual cofiltered index of compact open
  levels below `H₀` of [Va3, 3.2.3 2)];
* `FullPrimeToPICM.levelDiagram`, `FullPrimeToPICM.levelCone` — the actual
  diagram of finite levels and the actual cone with apex `𝓜`;
* `FullPrimeToPICM.isLimitLevelCone` — that cone is an actual limit cone: the
  restriction of `isLimitOfLevels` to the cofinal subsystem below `H₀`;
* `FullPrimeToPICM.compactSpace_model`, `FullPrimeToPICM.quasiCompact_model` —
  the full model is a quasi-compact scheme, and its structure morphism is a
  quasi-compact morphism.
-/

noncomputable section

namespace VasiuICM
namespace FullHeckeICM

open CategoryTheory AlgebraicGeometry Limits
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

namespace FullPrimeToPICM

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}

/-- **The compact open levels below the base level `H₀`** of [Va3, 3.2.3 2)].

These are exactly the levels at which the source asserts finite type of the
quotient and finiteness of the transitions. -/
abbrev BelowBaseLevel (X : FullPrimeToPICM Γ O T) : Type :=
  {H : CompactOpenSubgroup Γ // H.toSubgroup ≤ X.baseLevel.toSubgroup}

/-- Levels below `H₀` are ordered by inclusion of subgroups, so that the
transition morphisms of [Va3, 3.2.3 2)] go from a finer level to a coarser
one. -/
instance belowBaseLevelPreorder (X : FullPrimeToPICM Γ O T) : Preorder X.BelowBaseLevel where
  le i j := i.1.toSubgroup ≤ j.1.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ h h' := le_trans h h'

/-- The levels below `H₀` form an actual cofiltered index: `H₀` itself is one,
and the intersection of two compact open subgroups is again a compact open
subgroup contained in both (`CompactOpenSubgroup.inf`).  This is the source's
standing use of "pass to a smaller compact open level". -/
instance belowBaseLevelCofiltered (X : FullPrimeToPICM Γ O T) :
    IsCofiltered X.BelowBaseLevel := by
  haveI : Nonempty X.BelowBaseLevel := ⟨⟨X.baseLevel, le_rfl⟩⟩
  haveI : IsDirected X.BelowBaseLevel (· ≥ ·) := by
    refine ⟨fun i j => ?_⟩
    refine ⟨⟨i.1.inf j.1, le_trans (CompactOpenSubgroup.inf_le_left _ _) i.2⟩, ?_, ?_⟩
    · exact CompactOpenSubgroup.inf_le_left _ _
    · exact CompactOpenSubgroup.inf_le_right _ _
  -- Mathlib Dec 2026: the named instance is gone; instance search finds it from directedness.
  infer_instance

/-- **The level `H^p ∩ H₀`**, viewed as an index below the base level.  It is the
witness of cofinality of the subsystem below `H₀` inside the full system of
compact open levels of [Va3, 3.2.3 2)]. -/
def meetIndex (X : FullPrimeToPICM Γ O T) (H : CompactOpenSubgroup Γ) : X.BelowBaseLevel :=
  ⟨H.inf X.baseLevel, CompactOpenSubgroup.inf_le_right _ _⟩

@[simp] theorem meetIndex_coe (X : FullPrimeToPICM Γ O T) (H : CompactOpenSubgroup Γ) :
    (X.meetIndex H).1 = H.inf X.baseLevel := rfl

/-- **The actual diagram of finite levels below `H₀`** ([Va3, 3.2.3 2)]): the
quotients `𝓜/H^p` with the natural transition morphisms. -/
def levelDiagram (X : FullPrimeToPICM Γ O T) : X.BelowBaseLevel ⥤ Scheme.{0} where
  obj i := (X.levels i.1).Q
  map f := X.levels.transition (leOfHom f)
  map_id i := X.levels.transition_refl i.1
  map_comp f g := (X.levels.transition_comp (leOfHom f) (leOfHom g)).symm

omit [IsTopologicalGroup Γ] in
@[simp] theorem levelDiagram_obj (X : FullPrimeToPICM Γ O T) (i : X.BelowBaseLevel) :
    X.levelDiagram.obj i = (X.levels i.1).Q := rfl

omit [IsTopologicalGroup Γ] in
@[simp] theorem levelDiagram_map (X : FullPrimeToPICM Γ O T) {i j : X.BelowBaseLevel}
    (f : i ⟶ j) : X.levelDiagram.map f = X.levels.transition (leOfHom f) := rfl

/-- **The actual cone with apex `𝓜`** over the diagram of finite levels: its
components are the actual projections `𝓜 ⟶ 𝓜/H^p`. -/
def levelCone (X : FullPrimeToPICM Γ O T) : Cone X.levelDiagram where
  pt := X.model
  π :=
    { app := fun i => (X.levels i.1).proj
      naturality := by
        intro i j f
        simp [levelDiagram] }

omit [IsTopologicalGroup Γ] in
@[simp] theorem levelCone_pt (X : FullPrimeToPICM Γ O T) : X.levelCone.pt = X.model := rfl

omit [IsTopologicalGroup Γ] in
@[simp] theorem levelCone_π_app (X : FullPrimeToPICM Γ O T) (i : X.BelowBaseLevel) :
    X.levelCone.π.app i = (X.levels i.1).proj := rfl

section Limit

variable (X : FullPrimeToPICM Γ O T) (s : Cone X.levelDiagram)

/-- The compatible family over **all** compact open levels obtained from a cone
over the subsystem below `H₀`: at an arbitrary level `H` one uses the component
at `H ∩ H₀` followed by the transition to `H`.  This is the cofinality of the
subsystem, written out. -/
def coneFamily (H : CompactOpenSubgroup Γ) : s.pt ⟶ (X.levels H).Q :=
  s.π.app (X.meetIndex H) ≫ X.levels.transition (CompactOpenSubgroup.inf_le_left H X.baseLevel)

theorem coneFamily_compat ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    coneFamily X s H₁ ≫ X.levels.transition h = coneFamily X s H₂ := by
  have hinf : X.meetIndex H₁ ≤ X.meetIndex H₂ := by
    intro x hx
    exact ⟨h hx.1, hx.2⟩
  have hstep := s.w (homOfLE hinf)
  simp only [levelDiagram_map] at hstep
  calc coneFamily X s H₁ ≫ X.levels.transition h
      = s.π.app (X.meetIndex H₁) ≫
          (X.levels.transition (CompactOpenSubgroup.inf_le_left H₁ X.baseLevel) ≫
            X.levels.transition h) := by
        rw [coneFamily, Category.assoc]
    _ = s.π.app (X.meetIndex H₁) ≫
          X.levels.transition (le_trans (leOfHom (homOfLE hinf))
            (CompactOpenSubgroup.inf_le_left H₂ X.baseLevel)) := by
        rw [X.levels.transition_comp]
    _ = (s.π.app (X.meetIndex H₁) ≫ X.levels.transition (leOfHom (homOfLE hinf))) ≫
          X.levels.transition (CompactOpenSubgroup.inf_le_left H₂ X.baseLevel) := by
        rw [Category.assoc, X.levels.transition_comp]
    _ = coneFamily X s H₂ := by rw [hstep]; rfl

/-- The morphism to `𝓜` produced by the projective-limit clause
`isLimitOfLevels` from a cone over the subsystem below `H₀`. -/
def limitLift : s.pt ⟶ X.model :=
  (X.isLimitOfLevels (coneFamily X s) (coneFamily_compat X s)).choose

theorem limitLift_proj (H : CompactOpenSubgroup Γ) :
    limitLift X s ≫ (X.levels H).proj = coneFamily X s H :=
  (X.isLimitOfLevels (coneFamily X s) (coneFamily_compat X s)).choose_spec.1 H

theorem limitLift_unique (m : s.pt ⟶ X.model)
    (hm : ∀ H : CompactOpenSubgroup Γ, m ≫ (X.levels H).proj = coneFamily X s H) :
    m = limitLift X s :=
  (X.isLimitOfLevels (coneFamily X s) (coneFamily_compat X s)).choose_spec.2 m hm

/-- **The projective-limit clause of [Va3, 3.2.3 2)], restricted to the cofinal
subsystem of levels below `H₀`**: `𝓜` is the actual inverse limit of the finite
levels `𝓜/H^p` with `H^p ⊆ H₀`.

Cofinality is the statement that every compact open level contains
`H^p ∩ H₀`, so a compatible family on the subsystem extends canonically to the
whole system, where the source clause applies. -/
def isLimitLevelCone : IsLimit X.levelCone where
  lift s := limitLift X s
  fac s i := by
    have h := limitLift_proj X s i.1
    have hle : X.meetIndex i.1 ≤ i := CompactOpenSubgroup.inf_le_left _ _
    have hw := s.w (homOfLE hle)
    simp only [levelDiagram_map] at hw
    simp only [levelCone_π_app]
    rw [h, coneFamily]
    exact hw
  uniq s m hm := by
    refine limitLift_unique X s m fun H => ?_
    have hproj : (X.levels (H.inf X.baseLevel)).proj ≫
        X.levels.transition (CompactOpenSubgroup.inf_le_left H X.baseLevel) =
        (X.levels H).proj := X.levels.proj_transition _
    calc m ≫ (X.levels H).proj
        = m ≫ (X.levels (H.inf X.baseLevel)).proj ≫
            X.levels.transition (CompactOpenSubgroup.inf_le_left H X.baseLevel) := by
          rw [hproj]
      _ = (m ≫ (X.levels (H.inf X.baseLevel)).proj) ≫
            X.levels.transition (CompactOpenSubgroup.inf_le_left H X.baseLevel) := by
          rw [Category.assoc]
      _ = coneFamily X s H := by
          rw [show m ≫ (X.levels (H.inf X.baseLevel)).proj = s.π.app (X.meetIndex H) from
            hm (X.meetIndex H)]
          rfl

end Limit

/-- **The full prime-to-`p` model is a quasi-compact scheme.**

Informal source: [Va3, 3.2.3 2)] in both its halves — finite type of the
quotients `𝓜/H^p` below `H₀` and finiteness of the transitions between them,
together with `𝓜 = lim_{H^p} 𝓜/H^p`.

The proof is the actual inverse-limit theorem
`AlgebraicGeometry.Scheme.compactSpace_of_isLimit` (EGA IV 8, stacks 01Z2): the
index of levels below `H₀` is cofiltered, the transitions are finite hence
affine morphisms, and each level is quasi-compact, being of finite type over the
affine base. -/
theorem compactSpace_model (X : FullPrimeToPICM Γ O T) : CompactSpace X.model := by
  haveI haff : ∀ {i j : X.BelowBaseLevel} (f : i ⟶ j), IsAffineHom (X.levelDiagram.map f) := by
    intro i j f
    haveI : IsFinite (X.levels.transition (leOfHom f)) :=
      X.isSmoothTower.finite (leOfHom f) j.2
    exact inferInstanceAs (IsAffineHom (X.levels.transition (leOfHom f)))
  haveI hcpt : ∀ i : X.BelowBaseLevel, CompactSpace (X.levelDiagram.obj i) := by
    intro i
    haveI : QuasiCompact (X.levels i.1).structMor := X.isSmoothTower.quasiCompact i.2
    show CompactSpace ((X.levels i.1).Q : Scheme.{0})
    haveI : CompactSpace ((ICMGeometry.baseScheme O) : Scheme.{0}) :=
      inferInstanceAs (CompactSpace (Spec (CommRingCat.of O)))
    exact QuasiCompact.compactSpace_of_compactSpace (X.levels i.1).structMor
  exact Scheme.compactSpace_of_isLimit X.levelDiagram X.levelCone X.isLimitLevelCone

/-- **Quasi-compactness of the full prime-to-`p` integral canonical model over
its arithmetic base.**

Informal source: [Va3, 3.2.3 2)].  This is the property that the modular
production path needs of the ambient model of Va3 6.2.3, and it is here a
theorem about the *full* object `𝓜`, not an assumption and not a substitution of
`𝓜` by one of its finite levels: the model is a quasi-compact scheme
(`compactSpace_model`) and the base `Spec O` is affine, hence
quasi-separated. -/
theorem quasiCompact_model (X : FullPrimeToPICM Γ O T) : QuasiCompact X.modelStructure := by
  haveI := compactSpace_model X
  haveI : QuasiSeparatedSpace ((ICMGeometry.baseScheme O) : Scheme.{0}) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of O)))
  exact quasiCompact_of_compactSpace X.modelStructure

end FullPrimeToPICM

end FullHeckeICM
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.isLimitLevelCone
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.compactSpace_model
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.quasiCompact_model

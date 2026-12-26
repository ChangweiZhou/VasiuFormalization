import RequestProject.Conditional.FiniteLevelIntegralModels
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# The level tower below `H₀` as a Mathlib limit

For a finite-level system `D` of quotients `M → M/H` and a level `H₀`, the levels below `H₀` form
a cofiltered diagram `belowLevelDiagram D H₀` of schemes, and the projections form a cone on it with
point `M`. If `M` has the universal property of the limit of all levels (the `isLimitOfLevels`
clause of `FullPrimeToPICM`), this cone is a limit cone in Mathlib's sense, so Mathlib's results
on inverse limits with affine transition maps (`AffineTransitionLimit`) apply.
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
  (H₀ : CompactOpenSubgroup Γ)

/-- The levels below `H₀`. -/
abbrev LevelsBelow : Type := {H : CompactOpenSubgroup Γ // H.toSubgroup ≤ H₀.toSubgroup}

instance : Preorder (LevelsBelow H₀) := Preorder.lift (fun H => H.1.toSubgroup)

/-- The diagram of levels below `H₀`. -/
def belowLevelDiagram : LevelsBelow H₀ ⥤ Scheme.{0} where
  obj H := (D H.1).Q
  map h := D.transition (leOfHom h)
  map_id H := D.transition_refl H.1
  map_comp h h' := (D.transition_comp (leOfHom h) (leOfHom h')).symm

/-- The cone of projections. -/
def belowLevelCone : Cone (belowLevelDiagram D H₀) where
  pt := M
  π := { app H := (D H.1).proj
         naturality _ _ h := by
           simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
           exact (D.proj_transition (leOfHom h)).symm }

instance : IsCofiltered (LevelsBelow H₀) where
  nonempty := ⟨⟨H₀, le_rfl⟩⟩
  cone_objs H H' := ⟨⟨H.1.inf H'.1, (CompactOpenSubgroup.inf_le_left H.1 H'.1).trans H.2⟩,
    homOfLE (CompactOpenSubgroup.inf_le_left H.1 H'.1),
    homOfLE (CompactOpenSubgroup.inf_le_right H.1 H'.1), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

/-- The universal property of `M` as the limit of all levels. -/
def IsLimitOfAllLevels : Prop :=
  ∀ ⦃Z : Scheme.{0}⦄ (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (D H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      g H₁ ≫ D.transition h = g H₂) →
    ∃! v : Z ⟶ M, ∀ H, v ≫ (D H).proj = g H

variable {D H₀}

/-- The cone of projections below `H₀` is a limit cone. -/
def belowLevelCone_isLimit (hlim : IsLimitOfAllLevels D) : IsLimit (belowLevelCone D H₀) := by
  -- extend a cone over the levels below `H₀` to all levels
  let below : ∀ H : CompactOpenSubgroup Γ, LevelsBelow H₀ := fun H =>
    ⟨H.inf H₀, CompactOpenSubgroup.inf_le_right H H₀⟩
  let ext : ∀ (s : Cone (belowLevelDiagram D H₀)) (H : CompactOpenSubgroup Γ), s.pt ⟶ (D H).Q :=
    fun s H => s.π.app (below H) ≫ D.transition (CompactOpenSubgroup.inf_le_left H H₀)
  have hext : ∀ s : Cone (belowLevelDiagram D H₀), ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
      (h : H₁.toSubgroup ≤ H₂.toSubgroup), ext s H₁ ≫ D.transition h = ext s H₂ := by
    intro s H₁ H₂ h
    have hle : (below H₁).1.toSubgroup ≤ (below H₂).1.toSubgroup :=
      inf_le_inf_right _ h
    have hw := s.w (homOfLE hle : below H₁ ⟶ below H₂)
    calc (s.π.app (below H₁) ≫ D.transition (CompactOpenSubgroup.inf_le_left H₁ H₀)) ≫
          D.transition h
        = s.π.app (below H₁) ≫ (D.transition (CompactOpenSubgroup.inf_le_left H₁ H₀) ≫
            D.transition h) := Category.assoc _ _ _
      _ = s.π.app (below H₁) ≫ D.transition ((CompactOpenSubgroup.inf_le_left H₁ H₀).trans h) :=
          congrArg (s.π.app (below H₁) ≫ ·) (D.transition_comp _ _)
      _ = s.π.app (below H₁) ≫ (D.transition hle ≫
            D.transition (CompactOpenSubgroup.inf_le_left H₂ H₀)) :=
          congrArg (s.π.app (below H₁) ≫ ·) (D.transition_comp _ _).symm
      _ = (s.π.app (below H₁) ≫ D.transition hle) ≫
            D.transition (CompactOpenSubgroup.inf_le_left H₂ H₀) := (Category.assoc _ _ _).symm
      _ = s.π.app (below H₂) ≫ D.transition (CompactOpenSubgroup.inf_le_left H₂ H₀) :=
          congrArg (· ≫ D.transition (CompactOpenSubgroup.inf_le_left H₂ H₀)) hw
  have hbelow : ∀ (s : Cone (belowLevelDiagram D H₀)) (H : LevelsBelow H₀),
      ext s H.1 = s.π.app H := by
    intro s H
    have hle : (below H.1).1.toSubgroup ≤ H.1.toSubgroup :=
      CompactOpenSubgroup.inf_le_left H.1 H₀
    exact s.w (homOfLE hle : below H.1 ⟶ H)
  refine
    { lift := fun s => (hlim (ext s) (hext s)).exists.choose
      fac := fun s H => ?_
      uniq := fun s m hm => ?_ }
  · change _ ≫ (D H.1).proj = _
    rw [(hlim (ext s) (hext s)).exists.choose_spec H.1, hbelow]
  · refine (hlim (ext s) (hext s)).unique ?_ (hlim (ext s) (hext s)).exists.choose_spec
    intro H
    have h1 : m ≫ (D (below H).1).proj = s.π.app (below H) := hm (below H)
    change m ≫ (D H).proj = s.π.app (below H) ≫ _
    calc m ≫ (D H).proj
        = m ≫ ((D (below H).1).proj ≫ D.transition (CompactOpenSubgroup.inf_le_left H H₀)) :=
          congrArg (m ≫ ·) (D.proj_transition _).symm
      _ = (m ≫ (D (below H).1).proj) ≫ D.transition (CompactOpenSubgroup.inf_le_left H H₀) :=
          (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ D.transition (CompactOpenSubgroup.inf_le_left H H₀)) h1

end VasiuICM.FiniteLevel

/-! ## Sections over a level-`i` affine open are fixed by an open subgroup -/

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} {D : FiniteLevelSystem ρ}
  {H₀ : CompactOpenSubgroup Γ}

theorem resLE_eq_of_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.resLE U V e = g.resLE U V e' := by
  subst h; rfl

/-- For `k ∈ H`, the action of `k` preserves `π_H⁻¹ W`. -/
theorem preimage_proj_le (H : CompactOpenSubgroup Γ) (W : (D H).Q.Opens) {k : Γ}
    (hk : k ∈ H.toSubgroup) :
    (D H).proj ⁻¹ᵁ W ≤ (ρ k).toHom ⁻¹ᵁ ((D H).proj ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, (D H).isQuotient.invariant k hk]

/-- **Continuity of the action on sections (input (L7) of the IsGood route, now a theorem).**
If `M` is the limit of its levels and the transitions below `H₀` are affine, then every section
of `M` over the preimage of an affine open `W` of a level `i ≤ H₀` is fixed by the action of
some smaller level `H_j`. -/
theorem exists_level_fixing_section (hlim : IsLimitOfAllLevels D)
    [hA : ∀ {i j : LevelsBelow H₀} (h : i ⟶ j), IsAffineHom ((belowLevelDiagram D H₀).map h)]
    (i : LevelsBelow H₀) (W : (D i.1).Q.Opens) (hW : IsAffineOpen W)
    (s : Γ(((D i.1).proj ⁻¹ᵁ W : M.Opens), ⊤)) :
    ∃ (j : LevelsBelow H₀) (hji : j.1.toSubgroup ≤ i.1.toSubgroup),
      ∀ k (hk : k ∈ j.1.toSubgroup),
        ((ρ k).toHom.resLE _ _ (preimage_proj_le i.1 W (hji hk))).appTop s = s := by
  have hc := belowLevelCone_isLimit (H₀ := H₀) hlim
  haveI : ∀ j : Over i, IsAffine ((opensDiagram (belowLevelDiagram D H₀) i W).obj j) :=
    fun j => by
      have h := hA (j.hom : j.left ⟶ i)
      exact @IsAffineOpen.preimage _ _ _ hW ((belowLevelDiagram D H₀).map j.hom) h
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit _ _
    (isLimitOpensCone (belowLevelDiagram D H₀) (belowLevelCone D H₀) hc i W) s
  refine ⟨j.left, leOfHom j.hom, fun k hk => ?_⟩
  have hinv : (ρ k).toHom ≫ (D j.left.1).proj = (D j.left.1).proj :=
    (D j.left.1).isQuotient.invariant k hk
  have key : (ρ k).toHom.resLE _ _ (preimage_proj_le i.1 W ((leOfHom j.hom) hk)) ≫
      (opensCone (belowLevelDiagram D H₀) (belowLevelCone D H₀) i W).π.app j =
      (opensCone (belowLevelDiagram D H₀) (belowLevelCone D H₀) i W).π.app j :=
    (Scheme.Hom.resLE_comp_resLE _ _ _ _).trans (resLE_eq_of_eq hinv _ _ _ _)
  rw [← ht]
  have e := congrArg (fun φ => (Scheme.Hom.appTop φ).hom t) key
  have e2 := congrArg (fun φ => φ.hom t) (Scheme.Hom.comp_appTop
    ((ρ k).toHom.resLE _ _ (preimage_proj_le i.1 W ((leOfHom j.hom) hk)))
    ((opensCone (belowLevelDiagram D H₀) (belowLevelCone D H₀) i W).π.app j))
  exact e2.symm.trans e

end VasiuICM.FiniteLevel

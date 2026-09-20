import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# The projective-limit clause through a cofinal family of levels

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2): "`𝓜 = lim_{H^p} 𝓜/H^p`", the projective
  limit being taken over **all** compact open subgroups `H^p` of `G(𝔸_f^p)`.
* `Va3_src/Va3_2003.tex`, §2.1 and [De2, 2.7.1]: the continuity condition which
  that limit expresses; in practice one verifies it on the *principal* levels
  `K(N)^p`, which form a fundamental system of neighbourhoods of the identity.

## What this module supplies

The source always verifies the projective-limit clause on a convenient cofinal
system of levels (for the modular tower: the principal congruence levels
`K(N)^p`, ordered by divisibility), never on the full lattice of compact open
subgroups.  This module makes that step a **theorem** instead of a gap:

* `FiniteLevelSystem.IsCofinalLevelIndex` — the exact cofinality hypothesis: an
  index family `lev : I → CompactOpenSubgroup Γ` such that every compact open
  level contains some `lev i`;
* `FiniteLevelSystem.isLimitOfLevels_of_cofinal` — if the model is the
  projective limit of the levels `lev i` (`i : I`) then it is the projective
  limit of **all** compact open levels.  This is exactly the shape of the
  `isLimitOfLevels` clause of the prime-to-`p` carriers;
* `FiniteLevelSystem.cofinal_of_isLimitOfLevels` — the converse restriction, so
  that the two formulations are interchangeable;
* `FiniteLevelSystem.isCofinalLevelIndex_of_inf_mem` — a cofinal family below a
  base level is cofinal outright, obtained by intersecting with the base level.

Nothing here constructs a limit: it transports a limit universal property along
a cofinal reindexing, which is the usual cofinality argument for cofiltered
limits written out for this concrete diagram shape.
-/

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory

universe u v

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  {ρ : HeckeAction Γ f}

/-- **A cofinal index family of levels** ([Va3, 3.2.3 2)] is verified on such a
family, e.g. on the principal congruence levels): every compact open level
contains a member of the family. -/
def IsCofinalLevelIndex {I : Type*} (lev : I → CompactOpenSubgroup Γ) : Prop :=
  ∀ H : CompactOpenSubgroup Γ, ∃ i, (lev i).toSubgroup ≤ H.toSubgroup

/-- A family which is cofinal below a fixed base level `H₀` is cofinal outright:
intersect an arbitrary level with `H₀`.  (Levels are closed under intersection,
`CompactOpenSubgroup.inf`.) -/
theorem isCofinalLevelIndex_of_below [IsTopologicalGroup Γ] {I : Type*}
    (lev : I → CompactOpenSubgroup Γ) (H₀ : CompactOpenSubgroup Γ)
    (h : ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ H₀.toSubgroup →
      ∃ i, (lev i).toSubgroup ≤ H.toSubgroup) :
    IsCofinalLevelIndex lev := by
  intro H
  obtain ⟨i, hi⟩ := h (CompactOpenSubgroup.inf H H₀) inf_le_right
  exact ⟨i, hi.trans inf_le_left⟩

namespace FiniteLevelSystem

variable (D : FiniteLevelSystem ρ)

/-- **The projective-limit clause on a cofinal family implies the projective
limit clause on all compact open levels** ([Va3, 3.2.3 2)]).

Given compatible morphisms to *all* the finite-level quotients, restrict them to
the cofinal family, use the limit property there to get the unique morphism to
the model, and recover the remaining components through the transition
morphisms `𝓜/lev i ⟶ 𝓜/H` given by `lev i ≤ H`. -/
theorem isLimitOfLevels_of_cofinal {I : Type*} (lev : I → CompactOpenSubgroup Γ)
    (hcof : IsCofinalLevelIndex lev)
    (hlim : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ i : I, Z ⟶ (D (lev i)).Q),
      (∀ (i j : I) (h : (lev i).toSubgroup ≤ (lev j).toSubgroup),
        g i ≫ D.transition h = g j) →
      ∃! v : Z ⟶ M, ∀ i, v ≫ (D (lev i)).proj = g i) :
    ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (D H).Q),
      (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
        g H₁ ≫ D.transition h = g H₂) →
      ∃! v : Z ⟶ M, ∀ H, v ≫ (D H).proj = g H := by
  intro Z g hg
  obtain ⟨v, hv, huniq⟩ := hlim (fun i => g (lev i)) (fun i j h => hg h)
  refine ⟨v, fun H => ?_, fun w hw => huniq w (fun i => hw (lev i))⟩
  obtain ⟨i, hi⟩ := hcof H
  rw [← D.proj_transition hi, ← Category.assoc, hv i, hg hi]

/-- **The converse restriction**: if the model is the projective limit of all
compact open levels then it is the projective limit of any cofinal family.  With
`isLimitOfLevels_of_cofinal` this shows the two formulations of [Va3, 3.2.3 2)]
are equivalent. -/
theorem cofinal_of_isLimitOfLevels [IsTopologicalGroup Γ] {I : Type*} (lev : I → CompactOpenSubgroup Γ)
    (hcof : IsCofinalLevelIndex lev)
    (hlim : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (D H).Q),
      (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
        g H₁ ≫ D.transition h = g H₂) →
      ∃! v : Z ⟶ M, ∀ H, v ≫ (D H).proj = g H) :
    ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ i : I, Z ⟶ (D (lev i)).Q),
      (∀ (i j : I) (h : (lev i).toSubgroup ≤ (lev j).toSubgroup),
        g i ≫ D.transition h = g j) →
      ∃! v : Z ⟶ M, ∀ i, v ≫ (D (lev i)).proj = g i := by
  intro Z g hg
  classical
  -- extend the family from the cofinal index to all levels, through a chosen
  -- refinement `lev (i H) ≤ H`
  let i : ∀ H : CompactOpenSubgroup Γ, I := fun H => (hcof H).choose
  have hi : ∀ H : CompactOpenSubgroup Γ, (lev (i H)).toSubgroup ≤ H.toSubgroup :=
    fun H => (hcof H).choose_spec
  let G : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (D H).Q := fun H => g (i H) ≫ D.transition (hi H)
  have hG : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      G H₁ ≫ D.transition h = G H₂ := by
    intro H₁ H₂ h
    have h₁ : (lev (i H₁)).toSubgroup ≤ (lev (i H₂)).toSubgroup ⊔ (lev (i H₁)).toSubgroup :=
      le_sup_right
    -- compare both sides after composing down to the level `H₂`
    have e₁ : G H₁ ≫ D.transition h = g (i H₁) ≫ D.transition ((hi H₁).trans h) := by
      rw [Category.assoc, D.transition_comp]
    have e₂ : G H₂ = g (i H₂) ≫ D.transition (hi H₂) := rfl
    rw [e₁, e₂]
    clear e₁ e₂ h₁
    -- both are the composite of `g` at a common refinement with a transition
    obtain ⟨k, hk⟩ := hcof (CompactOpenSubgroup.inf (lev (i H₁)) (lev (i H₂)))
    have hk₁ : (lev k).toSubgroup ≤ (lev (i H₁)).toSubgroup := hk.trans inf_le_left
    have hk₂ : (lev k).toSubgroup ≤ (lev (i H₂)).toSubgroup := hk.trans inf_le_right
    have r₁ : g k ≫ D.transition hk₁ = g (i H₁) := hg k (i H₁) hk₁
    have r₂ : g k ≫ D.transition hk₂ = g (i H₂) := hg k (i H₂) hk₂
    rw [← r₁, ← r₂, Category.assoc, Category.assoc, D.transition_comp, D.transition_comp]
  obtain ⟨v, hv, huniq⟩ := hlim G hG
  refine ⟨v, fun j => ?_, fun w hw => huniq w (fun H => ?_)⟩
  · have hvj := hv (lev j)
    rw [hvj]
    show g (i (lev j)) ≫ D.transition (hi (lev j)) = g j
    exact hg _ _ _
  · show w ≫ (D H).proj = g (i H) ≫ D.transition (hi H)
    rw [← hw (i H), Category.assoc, D.proj_transition]

end FiniteLevelSystem

end VasiuICM.FiniteLevel

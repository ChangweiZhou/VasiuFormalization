import RequestProject.Conditional.CofinalLevelLimit
import RequestProject.Conditional.HeckeEquivariantICM
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The pro-étale clause at every level below the base level

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.3 2): "there is a compact open
subgroup `H₀` … such that `𝓜` is a pro-étale cover of the smooth scheme `𝓜/H₀`".  The
same then holds for every `H ⊆ H₀`: the levels below `H` are cofinal, so `𝓜` is also the
limit of the finite étale tower below `𝓜/H`.

The prime-to-`p` carriers of this repository record the pro-étale clause only at the base
level (`isProEtaleAtBaseLevelData`), while the production's finite member is a finer
quotient `𝓜/K(N)^p`.  This module proves the clause at every `H ≤ H₀` from the limit
clause, the smooth level tower and flatness at `H₀`:

* **flatness** cancels along étale morphisms, because the diagonal of an étale morphism is
  an open immersion (`flat_hasOfPostcompProperty_etale`); so `𝓜 → 𝓜/H` is flat as soon as
  `𝓜 → 𝓜/H₀ = (𝓜 → 𝓜/H) ≫ (𝓜/H → 𝓜/H₀)` is;
* **surjectivity** is a compactness argument ([Stacks 01Z2], Mathlib's
  `Scheme.nonempty_of_isLimit`): over a point `y` of `𝓜/H` the fibres of the finer levels
  are nonempty affine schemes with affine transitions, and their limit is the fibre of `𝓜`;
* the **limit realization** below `H` comes from the limit clause over all compact open
  levels, restricted to the cofinal family of levels below `H`
  (`FiniteLevelSystem.cofinal_of_isLimitOfLevels`).

## Contents

* `IsSmoothLevelTower.mono` — the smooth tower below `H₀` is a smooth tower below `H`.
* `flat_proj_of_le` — `𝓜 → 𝓜/H` is flat if `𝓜 → 𝓜/H₀` is.
* `levelCone`, `isLimitLevelCone` — `𝓜` is the limit of the tower below `𝓜/H`.
* `surjective_proj_of_le` — `𝓜 → 𝓜/H` is surjective, for every `H ≤ H₀`.
* `isVasiuProEtaleCover_proj_of_le` — `𝓜 → 𝓜/H` is a Vasiu pro-étale cover.
-/

noncomputable section

namespace VasiuICM
namespace FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- **Flatness cancels along étale morphisms**: if `f ≫ g` is flat and `g` is étale, then
`f` is flat.  The diagonal of an étale morphism is an open immersion, hence flat. -/
instance flat_hasOfPostcompProperty_etale :
    MorphismProperty.HasOfPostcompProperty @Flat @Etale := by
  rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
  intro X Y g hg
  rw [MorphismProperty.diagonal_iff]
  haveI : Etale g := hg
  infer_instance

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {S M : Scheme.{u}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)

/-- A smooth level tower below `H₀` is a smooth level tower below any `H ≤ H₀`. -/
theorem IsSmoothLevelTower.mono {H₀ H : CompactOpenSubgroup Γ} (hD : IsSmoothLevelTower D H₀)
    (hH : H.toSubgroup ≤ H₀.toSubgroup) : IsSmoothLevelTower D H where
  smooth := fun _ h => hD.smooth (h.trans hH)
  locallyOfFiniteType := fun _ h => hD.locallyOfFiniteType (h.trans hH)
  quasiCompact := fun _ h => hD.quasiCompact (h.trans hH)
  etale := fun _ _ h h₂ => hD.etale h (h₂.trans hH)
  finite := fun _ _ h h₂ => hD.finite h (h₂.trans hH)
  surjective := fun _ _ h h₂ => hD.surjective h (h₂.trans hH)

/-- **Flatness propagates down the tower**: if `𝓜 → 𝓜/H₀` is flat then so is `𝓜 → 𝓜/H`
for every `H ≤ H₀`, because the transition `𝓜/H → 𝓜/H₀` is étale. -/
theorem flat_proj_of_le {H₀ H : CompactOpenSubgroup Γ} (hD : IsSmoothLevelTower D H₀)
    (hH : H.toSubgroup ≤ H₀.toSubgroup) (h₀ : Flat (D H₀).proj) : Flat (D H).proj := by
  have hcomp : Flat ((D H).proj ≫ D.transition hH) := by
    rw [D.proj_transition hH]
    exact h₀
  exact MorphismProperty.of_postcomp (W := @Flat) (W' := @Etale) _ (D.transition hH)
    (hD.etale hH le_rfl) hcomp

/-! ## The limit below a level -/

variable [IsTopologicalGroup Γ] {H₀ H : CompactOpenSubgroup Γ}

/-- The cone of `Y`-schemes with apex `𝓜 → 𝓜/H` over the finite étale tower below `𝓜/H`. -/
def levelCone (hD : IsSmoothLevelTower D H) :
    Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram where
  pt := Over.mk (D H).proj
  π :=
    { app := fun i => Over.homMk (D i.unop.1).proj (D.proj_transition i.unop.2)
      naturality := fun i j g => by
        ext
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Over.comp_left, Over.homMk_left]
        exact (D.proj_transition (leOfHom g.unop)).symm }

/-- **`𝓜` is the limit of the tower below `𝓜/H`**, as schemes, given the limit clause over
all compact open levels. -/
def isLimitLevelConeScheme (hD : IsSmoothLevelTower D H)
    (hlim : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ H' : CompactOpenSubgroup Γ, Z ⟶ (D H').Q),
      (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
        g H₁ ≫ D.transition h = g H₂) →
      ∃! v : Z ⟶ M, ∀ H', v ≫ (D H').proj = g H') :
    IsLimit ((Over.forget _).mapCone (levelCone D hD)) := by
  let lev : (HeckeICM.finiteEtaleTowerBelow D hD).Level → CompactOpenSubgroup Γ :=
    fun i => i.1
  have hcof : IsCofinalLevelIndex lev := by
    intro H'
    exact ⟨⟨CompactOpenSubgroup.inf H' H, CompactOpenSubgroup.inf_le_right _ _⟩,
      CompactOpenSubgroup.inf_le_left _ _⟩
  have hlim' := D.cofinal_of_isLimitOfLevels lev hcof hlim
  refine IsLimit.ofExistsUnique fun s => ?_
  obtain ⟨v, hv, huniq⟩ := hlim' (fun i => s.π.app (op i))
    (fun i j h => s.w (homOfLE (show j ≤ i from h)).op)
  exact ⟨v, fun i => hv i.unop, fun w hw => huniq w fun i => hw (op i)⟩

/-- The limit clause over all compact open levels, as a hypothesis shape. -/
def IsLimitOfLevels (D : FiniteLevelSystem ρ) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ H' : CompactOpenSubgroup Γ, Z ⟶ (D H').Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      g H₁ ≫ D.transition h = g H₂) →
    ∃! v : Z ⟶ M, ∀ H', v ≫ (D H').proj = g H'

/-- **`𝓜` is the limit of the tower below `𝓜/H` in the category of `𝓜/H`-schemes.** -/
def isLimitLevelCone (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D) :
    IsLimit (levelCone D hD) :=
  isLimitOfReflects (Over.forget _) (isLimitLevelConeScheme D hD hlim)

/-- **Surjectivity of `𝓜 → 𝓜/H`** from the limit clause and the smooth tower below `H`.

Over a point `y` of `𝓜/H`, pull the limit cone back along `Spec κ(y) → 𝓜/H` (a right
adjoint, so the pulled-back cone is still a limit) and forget to schemes (a connected
limit, so still a limit).  The pulled-back levels are finite over `Spec κ(y)`, hence
affine, and nonempty because the transitions are surjective; by [Stacks 01Z2]
(`Scheme.nonempty_of_isLimit`) their limit — the fibre of `𝓜` over `y` — is nonempty. -/
theorem surjective_proj (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D) :
    Surjective (D H).proj := by
  refine ⟨fun y => ?_⟩
  let T := HeckeICM.finiteEtaleTowerBelow D hD
  let g := (D H).Q.fromSpecResidueField y
  let E := T.overDiagram ⋙ Over.pullback g ⋙ Over.forget _
  have hc : IsLimit ((Over.forget _).mapCone ((Over.pullback g).mapCone (levelCone D hD))) :=
    isLimitOfPreserves (Over.forget _) (isLimitOfPreserves (Over.pullback g)
      (isLimitLevelCone D hD hlim))
  haveI hfin : ∀ i : T.Levelᵒᵖ, IsFinite (T.toBase i.unop) := fun i =>
    hD.finite i.unop.2 le_rfl
  haveI hsurj : ∀ i : T.Levelᵒᵖ, Surjective (T.toBase i.unop) := fun i =>
    T.toBase_surjective i.unop
  haveI haff : ∀ i : T.Levelᵒᵖ, IsAffine (E.obj i) := fun i => by
    change IsAffine (pullback (T.toBase i.unop) g)
    infer_instance
  haveI : ∀ i : T.Levelᵒᵖ, Nonempty (E.obj i) := fun i => by
    change Nonempty ↥(pullback (T.toBase i.unop) g)
    obtain ⟨z⟩ : Nonempty (Spec ((D H).Q.residueField y)) := inferInstance
    obtain ⟨w, -⟩ := (pullback.snd (T.toBase i.unop) g).surjective z
    exact ⟨w⟩
  obtain ⟨z⟩ := Scheme.nonempty_of_isLimit E _ hc
  change ↥(pullback (D H).proj g) at z
  refine ⟨(pullback.fst (D H).proj g).base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

/-- Surjectivity at every level below the base level. -/
theorem surjective_proj_of_le (hD : IsSmoothLevelTower D H₀) (hlim : IsLimitOfLevels D)
    (hH : H.toSubgroup ≤ H₀.toSubgroup) : Surjective (D H).proj :=
  surjective_proj D (hD.mono D hH) hlim

/-- **[Va3, 3.2.3 2)] at every level below the base level.**  If `𝓜` is the limit of all
its compact-open quotients, the tower below `H₀` is smooth, and `𝓜 → 𝓜/H₀` is flat, then
for every `H ≤ H₀` the projection `𝓜 → 𝓜/H` is a Vasiu pro-étale cover: the limit of the
finite étale tower below `𝓜/H`, flat and surjective. -/
theorem isVasiuProEtaleCover_proj_of_le (hD : IsSmoothLevelTower D H₀)
    (hlim : IsLimitOfLevels D) (hflat₀ : Flat (D H₀).proj)
    (hH : H.toSubgroup ≤ H₀.toSubgroup) :
    ProEtale.IsVasiuProEtaleCover (D H).proj :=
  let hDH := hD.mono D hH
  ⟨{ tower := HeckeICM.finiteEtaleTowerBelow D hDH
     realization :=
       { cone := levelCone D hDH
         isLimit := isLimitLevelCone D hDH hlim
         cover_surjective := surjective_proj D hDH hlim
         cover_flat := flat_proj_of_le D hD hH hflat₀ }
     iso := Iso.refl _
     iso_hom_structureMorphism := Category.id_comp _ }⟩

/-- **The pro-étale clause propagates down from the base level**: a pro-étale projection
`𝓜 → 𝓜/H₀` gives pro-étale projections `𝓜 → 𝓜/H` for every `H ≤ H₀`. -/
theorem isVasiuProEtaleCover_proj_of_proEtale_base (hD : IsSmoothLevelTower D H₀)
    (hlim : IsLimitOfLevels D) (h₀ : ProEtale.IsVasiuProEtaleCover (D H₀).proj)
    (hH : H.toSubgroup ≤ H₀.toSubgroup) :
    ProEtale.IsVasiuProEtaleCover (D H).proj :=
  isVasiuProEtaleCover_proj_of_le D hD hlim h₀.flat hH

end FiniteLevel
end VasiuICM

import RequestProject.Conditional.HeckeEquivariantICM
import RequestProject.Conditional.ProEtaleExtensionPropertyDescent

/-!
# The full prime-to-`p` Hecke integral canonical model, separated from its finite levels

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): "An integral model of `Sh_H(G,X)` over `O` is
  a faithfully flat scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous
  action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`."
* `Va3_src/Va3_2003.tex`, 3.2.3 2): "there is a compact open subgroup `H₀` of
  `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of compact open subgroups of
  `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism between
  **smooth schemes of finite type over `O`**"; equivalently, `𝓜` is a pro-étale
  cover of the smooth finite-type scheme `𝓜/H₀`.
* `Va3_src/Va3_2003.tex`, 3.2.3 3): the extension property (EP).
* `Va3_src/Va3_2003.tex`, 3.2.3 6): an integral canonical model is a *smooth
  integral model* in the sense of 3.2.3 2) having the EP.
* `Vasiu_integral_models_streamlined.tex`, §3: the same clauses.

## Why this module exists: a source-fidelity separation

The repository's `ICMGeometry.IsIntegralCanonicalModel` is a predicate on a
single morphism `f : M ⟶ Spec O` and contains the field

```text
smooth : Smooth f
```

with Mathlib's `AlgebraicGeometry.Smooth`, which includes local finite
presentation.  That is the right notion for a **finite level** `𝓜/H^p`.  It is
*not* what [Va3, 3.2.3 2)] asserts of the full object `𝓜`: `𝓜` is the
projective limit of the finite levels and is not of finite type over `O`, so it
carries the source's "smooth integral model" property (smoothness of its finite
quotients, finite étale transitions) rather than Mathlib smoothness.

`FullPrimeToPICM` is the source-facing predicate for the **full** object.  It
carries

* the model `𝓜`, faithfully flat over `Spec O` (surjective and flat — *not*
  Mathlib-smooth);
* the actual prime-to-`p` action of [Va3, 3.2.3 1)];
* the actual system of quotients `𝓜/H^p` over all actual compact open levels;
* [Va3, 3.2.3 2)] at a base level `H₀`: **smoothness lives here**, on the finite
  quotients, together with finite étale surjective transitions;
* the pro-étale realization of [Va3, 3.2.3 2)]: `𝓜 ⟶ 𝓜/H₀` is an actual
  `ProEtale.IsVasiuProEtaleCover`;
* the projective-limit clause: `𝓜 = lim_{H^p} 𝓜/H^p`;
* the level-wise extension clause, which is the only classical input of the
  extension property.

The extension property of [Va3, 3.2.3 3)] for the full object is then a
**theorem** (`FullPrimeToPICM.model_extensionProperty`), proved by the pro-étale
descent theorem `ProEtaleEP.hasExtensionProperty_of_levelwise`; it is not a
field of the structure.

The legacy finite-level predicate `ICMGeometry.IsIntegralCanonicalModel` is
derived only where it belongs:

* `isICM_quotient_of_ep` — for a finite quotient below `H₀`, from smoothness of
  that quotient (supplied by [Va3, 3.2.3 2)]) together with its own extension
  property;
* `isICM_of_smooth` — for the full object, only after a Mathlib smoothness
  hypothesis is supplied from outside; this is the legacy strengthening, and it
  is exactly the hypothesis that the source does not provide.

Finally `trivialFullPrimeToPICM` shows that the predicate is inhabited: every
one of its clauses, including the derived extension property, is verified for
the actual model `Spec ℤ_[5] ⟶ Spec ℤ_[5]` with the trivial prime-to-`p` group.
-/

noncomputable section

namespace VasiuICM
namespace FullHeckeICM

open CategoryTheory AlgebraicGeometry Limits
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

/-! ## 1. Compact open levels as an actual preorder -/

/-- The actual compact open prime-to-`p` levels of [Va3, 3.2.3 2)], regarded as
the index type of the finite-level system, ordered by inclusion of subgroups: a
finer level maps to a coarser one, `𝓜/H₁ ⟶ 𝓜/H₂` for `H₁ ⊆ H₂`. -/
def LevelIndex (Γ : Type) [Group Γ] [TopologicalSpace Γ] : Type :=
  CompactOpenSubgroup Γ

instance (Γ : Type) [Group Γ] [TopologicalSpace Γ] : Preorder (LevelIndex Γ) :=
  Preorder.lift (fun H : CompactOpenSubgroup Γ => H.toSubgroup)

/-! ## 2. The full prime-to-`p` object -/

/-- **Va3's integral canonical model as the full prime-to-`p` object**
([Va3, 3.2.3 1), 2), 3), 6)]).

Every field is an actual object or an actual source clause.  Note what is *not*
here: Mathlib smoothness of `model`.  [Va3, 3.2.3 2)] asserts smoothness of the
finite quotients `𝓜/H^p`, which is the field `isSmoothTower`; the full object is
their projective limit and is not of finite type over `O`.

Note also what is *derived* rather than assumed: the extension property of
[Va3, 3.2.3 3)] is the theorem `model_extensionProperty` below, proved from the
projective-limit clause and the level-wise extension clause. -/
structure FullPrimeToPICM (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    (O : Type) [CommRing O] (T : HealthyRegularTestClass O) where
  /-- **`𝓜`**: the actual full integral model. -/
  model : Scheme.{0}
  /-- Its actual structure morphism `𝓜 ⟶ Spec O`. -/
  modelStructure : model ⟶ baseScheme O
  /-- [Va3, 3.2.3 1)]: `𝓜` is actually surjective onto `Spec O`. -/
  model_surjective : Surjective modelStructure
  /-- [Va3, 3.2.3 1)]: `𝓜` is actually flat over `Spec O`; with the previous
  field this is "faithfully flat".  For a finite level this would follow from
  smoothness; for the full object it is an actual clause. -/
  model_flat : Flat modelStructure
  /-- **[Va3, 3.2.3 1)]**: the actual `G(𝔸_f^p)`-action on `𝓜` by actual
  automorphisms over `Spec O`. -/
  action : HeckeAction Γ modelStructure
  /-- **The actual quotients `𝓜/H^p`**, one for every actual compact open level,
  each with its actual universal property. -/
  levels : FiniteLevelSystem action
  /-- **The actual base level `H₀`** of [Va3, 3.2.3 2)]. -/
  baseLevel : CompactOpenSubgroup Γ
  /-- **[Va3, 3.2.3 2)]**: below `H₀` the quotients are actually smooth of finite
  type over `Spec O` and the transitions are actually finite étale surjective.
  *This is where the source puts smoothness.* -/
  isSmoothTower : IsSmoothLevelTower levels baseLevel
  /-- **[Va3, 3.2.3 2)], pro-étale formulation**: `𝓜` is an actual pro-étale
  cover of the finite-type smooth scheme `𝓜/H₀`. -/
  isProEtaleAtBaseLevel : ProEtale.IsVasiuProEtaleCover (levels baseLevel).proj
  /-- **`𝓜 = lim_{H^p} 𝓜/H^p`**: every compatible family of morphisms into the
  finite levels factors uniquely through `𝓜`.  This is the projective-limit half
  of [Va3, 3.2.3 2)], stated as an actual universal property. -/
  isLimitOfLevels : ∀ ⦃Z : Scheme.{0}⦄ (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (levels H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      g H₁ ≫ levels.transition h = g H₂) →
    ∃! v : Z ⟶ model, ∀ H, v ≫ (levels H).proj = g H
  /-- **The level-wise extension clause.**

  For every healthy regular test scheme `Y` over `O` and every `K`-morphism
  `u : Y_K ⟶ 𝓜_K` into the generic fibre of the **full** object, the induced
  `K`-morphism into each finite level extends uniquely to an `O`-morphism
  `Y ⟶ 𝓜/H^p`.

  This is strictly weaker than the extension property of the finite levels: only
  those finite-level `K`-morphisms which come from the full object have to
  extend.  (For the modular tower it is the classical statement that an elliptic
  curve over `K` with full prime-to-`p` level structure has good reduction; the
  extension property of a single finite modular level is *false*, see
  `RequestProject/Vasiu/StandardModularLevelThreeNoExtensionProperty.lean`.) -/
  levelwiseExtension : ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    ∀ u : genericFibre fY ⟶ genericFibre modelStructure,
      u ≫ genericFibreStruct modelStructure = genericFibreStruct fY →
      ∀ H : CompactOpenSubgroup Γ,
        ∃! v : {v : Y ⟶ (levels H).Q // v ≫ (levels H).structMor = fY},
          genericFibreMap v.1 v.2 =
            u ≫ genericFibreMap (levels H).proj (levels H).proj_structMor

namespace FullPrimeToPICM

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {O : Type} [CommRing O]
  {T : HealthyRegularTestClass O} (X : FullPrimeToPICM Γ O T)

/-! ### The extension property of the full object, by pro-étale descent -/

/-- **[Va3, 3.2.3 3)] for the full prime-to-`p` object, as a theorem.**

The extension property of `𝓜` is *not* assumed: it is proved from the two source
clauses `isLimitOfLevels` (`𝓜` is the projective limit of its compact-open
quotients) and `levelwiseExtension` (each induced finite-level `K`-morphism
extends uniquely), by the pro-étale descent theorem
`ProEtaleEP.hasExtensionProperty_of_levelwise`. -/
theorem model_extensionProperty : HasExtensionProperty T X.modelStructure := by
  haveI : Nonempty (LevelIndex Γ) := ⟨X.baseLevel⟩
  exact ProEtaleEP.hasExtensionProperty_of_levelwise
    (L := LevelIndex Γ) (obj := fun H => (X.levels H).Q)
    (str := fun H => (X.levels H).structMor) (proj := fun H => (X.levels H).proj)
    (transition := fun _ _ h => X.levels.transition h)
    (fun H => (X.levels H).proj_structMor)
    (fun _ _ h => X.levels.transition_structMor h)
    (fun _ _ h => X.levels.proj_transition h)
    (fun ⦃_Z⦄ g hg => X.isLimitOfLevels g fun ⦃_H₁ _H₂⦄ h => hg h)
    (fun ⦃_Y⦄ fY hY u hu H => X.levelwiseExtension fY hY u hu H)

/-- **The full object is an integral model of its own generic fibre**
([Va3, 3.2.3 1)]): it is faithfully flat over `Spec O` and has the extension
property.  Mathlib smoothness is deliberately absent. -/
theorem model_faithfullyFlat : Surjective X.modelStructure ∧ Flat X.modelStructure :=
  ⟨X.model_surjective, X.model_flat⟩

/-! ### The finite levels: this is where smoothness lives -/

/-- **[Va3, 3.2.3 2)]**: each finite-level quotient below the base level is
actually smooth over `Spec O`. -/
theorem quotient_smooth {H : CompactOpenSubgroup Γ} (h : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    Smooth (X.levels H).structMor :=
  X.isSmoothTower.smooth h

/-- **[Va3, 3.2.3 2)]**: each finite-level quotient below the base level is
actually of finite type over `Spec O`. -/
theorem quotient_finiteType {H : CompactOpenSubgroup Γ}
    (h : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    LocallyOfFiniteType (X.levels H).structMor ∧ QuasiCompact (X.levels H).structMor :=
  ⟨X.isSmoothTower.locallyOfFiniteType h, X.isSmoothTower.quasiCompact h⟩

/-- Every finite-level quotient is actually surjective onto `Spec O`: the
structure morphism of `𝓜` factors through it. -/
theorem quotient_surjective (H : CompactOpenSubgroup Γ) : Surjective (X.levels H).structMor := by
  haveI : Surjective ((X.levels H).proj ≫ (X.levels H).structMor) := by
    rw [(X.levels H).proj_structMor]; exact X.model_surjective
  exact Surjective.of_comp (f := (X.levels H).proj) _

/-- **[Va3, 3.2.3 2)]**: the transitions below the base level are actually finite
étale and surjective. -/
theorem transition_finiteEtale {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂ : H₂.toSubgroup ≤ X.baseLevel.toSubgroup) :
    Etale (X.levels.transition h) ∧ IsFinite (X.levels.transition h) ∧
      Surjective (X.levels.transition h) :=
  ⟨X.isSmoothTower.etale h h₂, X.isSmoothTower.finite h h₂, X.isSmoothTower.surjective h h₂⟩

/-- **The legacy finite-level predicate, derived where it belongs.**

A finite quotient `𝓜/H^p` below the base level which has its own extension
property is an `ICMGeometry.IsIntegralCanonicalModel`: smoothness comes from
[Va3, 3.2.3 2)] and surjectivity from the full model.  No clause of this
predicate is imposed on the full object.  (For the modular tower the extension
property of a finite level is refuted, so this theorem is not applicable there —
which is exactly the separation this module makes.) -/
theorem isICM_quotient_of_ep {H : CompactOpenSubgroup Γ}
    (h : H.toSubgroup ≤ X.baseLevel.toSubgroup)
    (hep : HasExtensionProperty T (X.levels H).structMor) :
    IsIntegralCanonicalModel T (X.levels H).structMor
      (genericFibreStruct (X.levels H).structMor)
      (Iso.refl (genericFibre (X.levels H).structMor)) where
  smooth := X.quotient_smooth h
  surjective := X.quotient_surjective H
  genericIso_over := Category.id_comp _
  extensionProperty := hep

/-- **The legacy full-object predicate, and the exact extra hypothesis it needs.**

`ICMGeometry.IsIntegralCanonicalModel` of the *full* model holds as soon as
Mathlib smoothness of `𝓜 ⟶ Spec O` is supplied from outside.  [Va3, 3.2.3 2)]
does **not** supply it — it asserts smoothness of the finite levels — so this
theorem isolates the legacy strengthening in one place instead of burying it in
the definition of the full object. -/
theorem isICM_of_smooth (hsm : Smooth X.modelStructure) :
    IsIntegralCanonicalModel T X.modelStructure
      (genericFibreStruct X.modelStructure) (Iso.refl (genericFibre X.modelStructure)) where
  smooth := hsm
  surjective := X.model_surjective
  genericIso_over := Category.id_comp _
  extensionProperty := X.model_extensionProperty

/-! ### The derived finite étale tower -/

/-- **The actual finite étale tower of [Va3, 3.2.3 2)]** over `𝓜/H₀`, whose index
type is the set of actual compact open levels contained in `H₀`. -/
def heckeEtaleTower [IsTopologicalGroup Γ] :
    ProEtale.FiniteEtaleTower (X.levels X.baseLevel).Q :=
  HeckeICM.finiteEtaleTowerBelow X.levels X.isSmoothTower

/-- **Nonconstancy criterion for the compact-open tower.**  If an actual element
`γ` of a coarser level `H₂` actually moves the projection to a finer level `H₁`,
then the transition `𝓜/H₁ ⟶ 𝓜/H₂` is not an isomorphism, and `γ ∉ H₁`. -/
theorem not_mem_of_moves {H₁ : CompactOpenSubgroup Γ} (γ : Γ)
    (hγ : (X.action γ).toHom ≫ (X.levels H₁).proj ≠ (X.levels H₁).proj) :
    γ ∉ H₁.toSubgroup :=
  fun hmem => hγ ((X.levels H₁).isQuotient.invariant γ hmem)

end FullPrimeToPICM

/-! ## 3. Nonvacuity -/

/-- **Nonvacuity of the full prime-to-`p` predicate**: the actual model
`Spec ℤ_[5] ⟶ Spec ℤ_[5]`, with the actual trivial action of the trivial
prime-to-`p` group, is an actual `FullPrimeToPICM`.

All the clauses are verified, not assumed: the quotients are the model itself,
the transitions are identities (hence finite étale), the projection to the base
level is the identity (hence an actual pro-étale cover), the model is trivially
the projective limit of its quotients, and the level-wise extension clause is the
actual extension property of `𝟙 (Spec ℤ_[5])`.  In particular the derived theorem
`model_extensionProperty` is not vacuous. -/
def trivialFullPrimeToPICM (T : HealthyRegularTestClass ℤ_[5]) :
    FullPrimeToPICM PUnit ℤ_[5] T where
  model := baseScheme ℤ_[5]
  modelStructure := 𝟙 _
  model_surjective := inferInstance
  model_flat := inferInstance
  action := trivialAction PUnit (𝟙 (baseScheme ℤ_[5]))
  levels := trivialSystem PUnit (𝟙 (baseScheme ℤ_[5]))
  baseLevel := CompactOpenSubgroup.top
  isSmoothTower := isSmoothLevelTower_trivialSystem _ _ _
  isProEtaleAtBaseLevel := ProEtale.isVasiuProEtaleCover_id _
  isLimitOfLevels := by
    intro Z g hg
    have hle : ∀ H₁ H₂ : CompactOpenSubgroup PUnit, H₁.toSubgroup ≤ H₂.toSubgroup := by
      intro H₁ H₂ x hx
      have hx1 : x = 1 := Subsingleton.elim _ _
      rw [hx1]
      exact H₂.toSubgroup.one_mem
    have hconst : ∀ H₁ H₂ : CompactOpenSubgroup PUnit, g H₁ = g H₂ := by
      intro H₁ H₂
      have h := hg (hle H₁ H₂)
      rw [trivialSystem_transition] at h
      simpa using! h
    refine ⟨g CompactOpenSubgroup.top, ?_, ?_⟩
    · intro H
      show g CompactOpenSubgroup.top ≫ 𝟙 _ = g H
      simpa using! hconst CompactOpenSubgroup.top H
    · intro v hv
      have h := hv CompactOpenSubgroup.top
      simpa using! h
  levelwiseExtension := by
    intro Y fY _ u hu H
    set D := trivialSystem PUnit (𝟙 (baseScheme ℤ_[5]))
    have hstr : (D H).structMor = 𝟙 (baseScheme ℤ_[5]) := trivialSystem_structMor _ _ _
    have hfY : fY ≫ (D H).structMor = fY := by rw [hstr, Category.comp_id]
    have hprojid : (D H).proj = 𝟙 (baseScheme ℤ_[5]) := rfl
    have hcond : genericFibreProj (𝟙 (baseScheme ℤ_[5])) =
        genericFibreStruct (𝟙 (baseScheme ℤ_[5])) ≫ genericInclusion ℤ_[5] := by
      have h := genericFibre_condition (𝟙 (baseScheme ℤ_[5]))
      rwa [Category.comp_id] at h
    refine ⟨⟨fY, hfY⟩, ?_, ?_⟩
    · refine genericFibre_hom_ext ?_ ?_
      · rw [Category.assoc, genericFibreMap_proj, genericFibreMap_proj, hprojid,
          Category.comp_id, hcond, ← Category.assoc, hu, ← genericFibre_condition fY]
      · rw [Category.assoc, genericFibreMap_struct, genericFibreMap_struct]
        exact hu.symm
    · rintro ⟨w, hw⟩ -
      refine Subtype.ext ?_
      rw [hstr] at hw
      simpa using! hw


end FullHeckeICM
end VasiuICM

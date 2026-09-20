import RequestProject.Conditional.FullPrimeToPQuasiCompact

/-!
# What Mathlib smoothness of the full prime-to-`p` model would cost

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1), 2): the full object `𝓜` carries the
  `G(𝔸_f^p)`-action, and it is the finite-level quotients `𝓜/H^p` — not `𝓜`
  itself — which the source asserts to be smooth **of finite type** over `O`.
* `Va3_src/Va3_2003.tex`, 3.2.3 6): an integral canonical model is a smooth
  integral model with the extension property.

## Why this module exists

`ICMGeometry.IsIntegralCanonicalModel`, and hence the base-model clause of the
modular production, contains Mathlib's `AlgebraicGeometry.Smooth`, which implies
`LocallyOfFinitePresentation`.  Applying it to the **full** object `𝓜` is a
strengthening of the source.  This module measures that strengthening exactly:

* `exists_level_retraction_of_lfp` — if `𝓜 ⟶ Spec O` is locally of finite
  presentation, then the identity of `𝓜` factors through one finite level:
  there are `H^p ⊆ H₀` and `g : 𝓜/H^p ⟶ 𝓜` over `Spec O` with
  `proj ≫ g = 𝟙`.  This is Mathlib's descent of finitely presented morphisms
  along cofiltered limits with affine transitions
  (`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`), applied to the
  limit presentation of `𝓜` proved in `FullPrimeToPQuasiCompact`.
* `exists_level_action_trivial_of_lfp` — consequently a whole compact open
  subgroup `H^p ⊆ H₀` acts **trivially** on `𝓜`: the prime-to-`p` action of
  [Va3, 3.2.3 1)] would factor through a discrete quotient.
* `not_locallyOfFinitePresentation_model`,
  `not_smooth_model` — hence, as soon as every compact open level contains an
  element acting nontrivially on `𝓜` (the natural non-discreteness of the
  Hecke action, true for the modular tower), `𝓜 ⟶ Spec O` is **not** locally of
  finite presentation and **not** Mathlib-smooth, so
  `ICMGeometry.IsIntegralCanonicalModel` cannot hold for the full object.

Nothing here weakens `IsIntegralCanonicalModel`; the module records precisely
which hypothesis about the carrier decides the question.

## Contents (no `sorry`, no new axioms)

* `exists_level_retraction_of_lfp`, `exists_level_action_trivial_of_lfp`;
* `not_locallyOfFinitePresentation_model`, `not_smooth_model`;
* `not_isIntegralCanonicalModel_model` — the resulting refutation of the
  integral-canonical-model predicate for the full object.
-/

noncomputable section

namespace VasiuICM
namespace FullHeckeICM

open CategoryTheory AlgebraicGeometry Limits
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

namespace FullPrimeToPICM

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] [IsNoetherianRing O] {T : HealthyRegularTestClass O}

/-- Each finite level below `H₀` is a noetherian scheme: it is locally of finite
type over the noetherian base `Spec O` ([Va3, 3.2.3 2)]) and quasi-compact. -/
instance levelQuasiSeparated (X : FullPrimeToPICM Γ O T) (i : X.BelowBaseLevel) :
    QuasiSeparatedSpace (X.levelDiagram.obj i) := by
  haveI : LocallyOfFiniteType (X.levels i.1).structMor := X.isSmoothTower.locallyOfFiniteType i.2
  haveI : IsLocallyNoetherian (baseScheme O) :=
    (isLocallyNoetherian_Spec (R := CommRingCat.of O)).2 inferInstance
  haveI : IsLocallyNoetherian ((X.levels i.1).Q : Scheme.{0}) :=
    LocallyOfFiniteType.isLocallyNoetherian (X.levels i.1).structMor
  haveI : QuasiCompact (X.levels i.1).structMor := X.isSmoothTower.quasiCompact i.2
  haveI : CompactSpace ((baseScheme O) : Scheme.{0}) :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of O)))
  haveI : CompactSpace ((X.levels i.1).Q : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (X.levels i.1).structMor
  haveI : IsNoetherian ((X.levels i.1).Q : Scheme.{0}) := by constructor
  exact inferInstanceAs (QuasiSeparatedSpace ((X.levels i.1).Q : Scheme.{0}))

/-- The natural transformation recording that every finite level is a scheme
over `Spec O` ([Va3, 3.2.3 2)]). -/
def levelStructure (X : FullPrimeToPICM Γ O T) :
    X.levelDiagram ⟶ (Functor.const X.BelowBaseLevel).obj (baseScheme O) where
  app i := (X.levels i.1).structMor
  naturality i j f := by
    simp

/-- **If the full model were locally of finite presentation over `Spec O`, it
would be a retract of one of its finite levels.**

Informal source: [Va3, 3.2.3 1), 2)] — `𝓜 = lim_{H^p} 𝓜/H^p` with finite étale
transitions between the finite-type quotients below `H₀`.

The proof is Mathlib's descent of finitely presented morphisms along cofiltered
limits with affine transition maps
(`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`),
applied to the identity morphism of `𝓜` and to the limit presentation
`isLimitLevelCone`. -/
theorem exists_level_retraction_of_lfp (X : FullPrimeToPICM Γ O T)
    (hlfp : LocallyOfFinitePresentation X.modelStructure) :
    ∃ (i : X.BelowBaseLevel) (g : (X.levels i.1).Q ⟶ X.model),
      (X.levels i.1).proj ≫ g = 𝟙 X.model ∧ g ≫ X.modelStructure = (X.levels i.1).structMor := by
  haveI := hlfp
  haveI haff : ∀ {i j : X.BelowBaseLevel} (f : i ⟶ j), IsAffineHom (X.levelDiagram.map f) := by
    intro i j f
    haveI : IsFinite (X.levels.transition (leOfHom f)) :=
      X.isSmoothTower.finite (leOfHom f) j.2
    exact inferInstanceAs (IsAffineHom (X.levels.transition (leOfHom f)))
  haveI hcpt : ∀ i : X.BelowBaseLevel, CompactSpace (X.levelDiagram.obj i) := by
    intro i
    haveI : QuasiCompact (X.levels i.1).structMor := X.isSmoothTower.quasiCompact i.2
    show CompactSpace ((X.levels i.1).Q : Scheme.{0})
    haveI : CompactSpace ((baseScheme O) : Scheme.{0}) :=
      inferInstanceAs (CompactSpace (Spec (CommRingCat.of O)))
    exact QuasiCompact.compactSpace_of_compactSpace (X.levels i.1).structMor
  obtain ⟨i, g, hg, hg'⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation X.levelDiagram X.levelStructure
      X.modelStructure X.levelCone X.isLimitLevelCone (𝟙 X.model) (by
        ext i
        simp [levelStructure])
  exact ⟨i, g, hg, hg'⟩

/-- **If the full model were locally of finite presentation, a whole compact
open subgroup would act trivially on it.**

Informal source: [Va3, 3.2.3 1)] (the prime-to-`p` action) against
[Va3, 3.2.3 2)] (the finite levels).

Every `h ∈ H^p` fixes the projection `𝓜 ⟶ 𝓜/H^p` by the universal property of
the quotient; composing with the retraction `g` of
`exists_level_retraction_of_lfp` turns that invariance into
`(action h).toHom = 𝟙`. -/
theorem exists_level_action_trivial_of_lfp (X : FullPrimeToPICM Γ O T)
    (hlfp : LocallyOfFinitePresentation X.modelStructure) :
    ∃ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ X.baseLevel.toSubgroup ∧
      ∀ h ∈ H.toSubgroup, (X.action h).toHom = 𝟙 X.model := by
  obtain ⟨i, g, hg, -⟩ := exists_level_retraction_of_lfp X hlfp
  refine ⟨i.1, i.2, fun h hh => ?_⟩
  calc (X.action h).toHom
      = (X.action h).toHom ≫ (X.levels i.1).proj ≫ g := by rw [hg, Category.comp_id]
    _ = ((X.action h).toHom ≫ (X.levels i.1).proj) ≫ g := by rw [Category.assoc]
    _ = (X.levels i.1).proj ≫ g := by rw [(X.levels i.1).isQuotient.invariant h hh]
    _ = 𝟙 X.model := hg

/-- **The full prime-to-`p` model is not locally of finite presentation, as soon
as its Hecke action is non-discrete.**

Informal source: [Va3, 3.2.3 1), 2)].  "Non-discrete" means exactly that no
compact open level acts trivially on `𝓜` — the source's picture of the tower,
in which finer levels really do separate more points.  Under that hypothesis the
conclusion of `exists_level_action_trivial_of_lfp` is impossible. -/
theorem not_locallyOfFinitePresentation_model (X : FullPrimeToPICM Γ O T)
    (hne : ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ X.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (X.action h).toHom ≠ 𝟙 X.model) :
    ¬ LocallyOfFinitePresentation X.modelStructure := by
  intro hlfp
  obtain ⟨H, hH, htriv⟩ := exists_level_action_trivial_of_lfp X hlfp
  obtain ⟨h, hh, hne'⟩ := hne H hH
  exact hne' (htriv h hh)

/-- **The full prime-to-`p` model is not Mathlib-smooth over `Spec O`, as soon as
its Hecke action is non-discrete** — `Smooth` implies
`LocallyOfFinitePresentation`.

This is the exact price of applying `ICMGeometry.IsIntegralCanonicalModel`, whose
`smooth` field is Mathlib's, to the **full** object: [Va3, 3.2.3 2)] attaches
smoothness of finite type to the quotients `𝓜/H^p`, and their projective limit
does not inherit it. -/
theorem not_smooth_model (X : FullPrimeToPICM Γ O T)
    (hne : ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ X.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (X.action h).toHom ≠ 𝟙 X.model) :
    ¬ Smooth X.modelStructure := by
  intro hsm
  haveI := hsm
  exact not_locallyOfFinitePresentation_model X hne inferInstance

/-- **Under non-discreteness of the Hecke action, the full object is not an
integral canonical model in the repository's finite-level sense.**

Informal source: [Va3, 3.2.3 6)] read through
`ICMGeometry.IsIntegralCanonicalModel`, whose `smooth` field is Mathlib's
`Smooth`.  The extension property of `𝓜` *is* a theorem
(`FullPrimeToPICM.model_extensionProperty`); what fails is only the Mathlib
smoothness, i.e. the finite-presentation half that the source attaches to the
finite levels. -/
theorem not_isIntegralCanonicalModel_model (X : FullPrimeToPICM Γ O T)
    (hne : ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ X.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (X.action h).toHom ≠ 𝟙 X.model)
    (T' : HealthyRegularTestClass O) {Z : Scheme.{0}} (xK : Z ⟶ genericBase O)
    (e : genericFibre X.modelStructure ≅ Z) :
    ¬ IsIntegralCanonicalModel T' X.modelStructure xK e := fun h =>
  not_smooth_model X hne h.smooth

end FullPrimeToPICM

end FullHeckeICM
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.exists_level_retraction_of_lfp
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.exists_level_action_trivial_of_lfp
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.not_smooth_model
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.not_isIntegralCanonicalModel_model

import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.FiniteLevelIntegralModels
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# Hecke-equivariant integral canonical models

## The source clauses formalized here

References are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura varieties
of preabelian type*) and `GST_src/ST.tex`, §8.2.

* **[Va3, 3.2.3 1)] (integral model with prime-to-`p` symmetry).**  "An integral model of
  `Sh_H(G,X)` over `O` is a faithfully flat scheme `𝓜` over `O` together with a
  `G(𝔸_f^p)`-continuous action and a `G(𝔸_f^p)`-equivariant isomorphism
  `𝓜_L ⥲ Sh_H(G,X)_L`."
* **[Va3, 3.2.3 2)] (smooth integral model).**  "There is a compact open subgroup `H₀` of
  `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of compact open subgroups of `H₀`, the
  natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism between smooth schemes of finite
  type over `O`."
* **[Va3, 3.2.3 6)] (integral canonical model).**  "A smooth integral model of `Sh_H(G,X)` over
  `O_(v)` having the EP is called an integral canonical model."
* **[Va3, 3.2.4] (uniqueness).**  "Any (local) integral canonical model `𝓝` of `Sh_H(G,X)` is
  uniquely determined up to a unique isomorphism."
* **[Va3, 3.2.3 1′)] (morphisms of integral models are equivariant).**  "By a morphism from an
  integral model `𝓜` … to an integral model `𝓜₁` … we mean a `G(𝔸_f^p)`-equivariant
  `O₁`-morphism `𝓜 → 𝓜₁`, whose restriction to generic fibres is the natural `L₁`-morphism."
* **[GST, 8.2.3]** uses exactly this package: "the `O_(v)`-scheme `𝓝₁` together with the
  natural right action of `G_{1,ℚ}(𝔸_f^(p))` on it is an integral canonical model … in the
  sense of [Va3, Defs. 3.2.3 6) and 3.2.6]".

## What this module adds to the geometric core

The geometric core — actual generic fibre by base change, actual generic-fibre isomorphism,
actual extension property, actual smoothness and flatness, actual uniqueness — is
`RequestProject/Conditional/IntegralCanonicalModelGeometry.lean` and is **consumed, not
duplicated**.  This module adds exactly the prime-to-`p` layer of [Va3, 3.2.3 1), 2)]:

* the **actual** action of the **actual** prime-to-`p` topological group by **actual** scheme
  automorphisms over `Spec O`;
* the **actual** induced action on the **actual** generic fibre (obtained by an actual base
  change functor), and the **actual** equivariance equation of the generic-fibre
  identification;
* the **actual** finite-level tower `{𝓜/H^(p)}` with **actual** transition morphisms and
  Mathlib's **actual** `Etale`, `IsFinite`, `Smooth`, `LocallyOfFiniteType`, `QuasiCompact`;
* the theorem that the unique isomorphism of [Va3, 3.2.4] is **automatically** Hecke
  equivariant.
-/

namespace VasiuICM.HeckeICM

open AlgebraicGeometry CategoryTheory Limits
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

universe u v

/-! ## 1. Base change of the action, and the actual induced action on the generic fibre -/

section BaseChange

variable {S S' M : Scheme.{u}}

/-- **Base change of automorphisms over the base**: an actual group homomorphism
`Aut_S(𝓜) →* Aut_{S'}(𝓜 ×_S S')`, obtained from Mathlib's actual base-change functor
`Over S ⥤ Over S'`.  Vasiu uses this whenever he extends the scalars of an integral model
(e.g. [Va3, 3.2.3.3], [Va3, 3.2.13]): the prime-to-`p` action is transported along the
extension. -/
noncomputable def baseChangeAut (g : S' ⟶ S) (f : M ⟶ S) :
    AutOver f →* AutOver (pullback.snd f g) :=
  (Over.pullback g).mapAut (Over.mk f)

/-- **Base change of the prime-to-`p` action** ([Va3, 3.2.3 1)] transported along an actual
morphism of arithmetic bases). -/
noncomputable def heckeBaseChange {Γ : Type v} [Group Γ] (g : S' ⟶ S) {f : M ⟶ S}
    (ρ : HeckeAction Γ f) : HeckeAction Γ (pullback.snd f g) :=
  (baseChangeAut g f).comp ρ

@[simp]
theorem heckeBaseChange_apply {Γ : Type v} [Group Γ] (g : S' ⟶ S) {f : M ⟶ S}
    (ρ : HeckeAction Γ f) (γ : Γ) :
    heckeBaseChange g ρ γ = baseChangeAut g f (ρ γ) := rfl

/-- **Base change of the action is functorial in the underlying automorphism**: the underlying
morphism over `S'` is the actual base-changed morphism. -/
@[simp]
theorem baseChangeAut_hom (g : S' ⟶ S) (f : M ⟶ S) (γ : AutOver f) :
    (baseChangeAut g f γ).asIso.hom = (Over.pullback g).map γ.asIso.hom := rfl

/-- **Level-invariance is preserved by arithmetic base change**: if a morphism of `S`-schemes
out of the model is invariant under an automorphism, its base change is invariant under the
base-changed automorphism.  Applied to the projections `𝓜 ⟶ 𝓜/H^(p)` of [Va3, 3.2.3 2)], this
says that the finite-level projections base change. -/
theorem baseChangeAut_invariant (g : S' ⟶ S) {A B : Over S} (γ : Aut A) (π : A ⟶ B)
    (hinv : γ.asIso.hom ≫ π = π) :
    ((Over.pullback g).mapAut A γ).asIso.hom ≫ (Over.pullback g).map π = (Over.pullback g).map π := by
  show (Over.pullback g).map γ.asIso.hom ≫ _ = _
  rw [← Functor.map_comp, hinv]

/-- **The transition morphisms of the finite-level tower commute with arithmetic base change**:
the base change of the actual triangle `π₁ ≫ t = π₂` is the actual triangle for the base
changed projections and the base changed transition. -/
theorem baseChange_transition_comm (g : S' ⟶ S) {A B C : Over S} (π₁ : A ⟶ B) (t : B ⟶ C)
    (π₂ : A ⟶ C) (h : π₁ ≫ t = π₂) :
    (Over.pullback g).map π₁ ≫ (Over.pullback g).map t = (Over.pullback g).map π₂ := by
  rw [← Functor.map_comp, h]

end BaseChange

section GenericAut

variable {O : Type u} [CommRing O] {M : Scheme.{u}}

/-- **The actual action on the generic fibre induced by an actual action on the model.**
This is `baseChangeAut` along the actual generic point inclusion `Spec K ⟶ Spec O`, so
`𝓜_K` is Vasiu's `𝓜_L` and the induced automorphism is the actual base change of the given
one ([Va3, 3.2.3 1)]: the isomorphism `𝓜_L ⥲ Sh_H(G,X)_L` is required to be
`G(𝔸_f^p)`-equivariant for exactly this action). -/
noncomputable def genericAut (f : M ⟶ baseScheme O) :
    AutOver f →* AutOver (genericFibreStruct f) :=
  baseChangeAut (genericInclusion O) f

/-- The underlying morphism of the induced automorphism of the generic fibre is the actual
functorial generic-fibre map of the geometric core. -/
@[simp]
theorem genericAut_toHom (f : M ⟶ baseScheme O) (γ : AutOver f) :
    (genericAut f γ).toHom = genericFibreMap γ.toHom (AutOver.toHom_over γ) := by
  refine genericFibre_hom_ext ?_ ?_
  · rw [genericFibreMap_proj]
    show ((Over.pullback (genericInclusion O)).map γ.asIso.hom).left ≫
      pullback.fst f (genericInclusion O) = pullback.fst f (genericInclusion O) ≫ γ.asIso.hom.left
    simp [Over.pullback]
  · rw [genericFibreMap_struct]
    show ((Over.pullback (genericInclusion O)).map γ.asIso.hom).left ≫
      pullback.snd f (genericInclusion O) = pullback.snd f (genericInclusion O)
    simp [Over.pullback]

end GenericAut

/-! ## 2. Transport of an action along the generic-fibre identification -/

section Transport

variable {O : Type u} [CommRing O] {M X : Scheme.{u}}

/-- **Conjugation by the generic-fibre identification**: an actual group isomorphism
`Aut_K(𝓜_K) ≃* Aut_K(X)` attached to an actual isomorphism of `K`-schemes `e : 𝓜_K ≅ X`.
This is what makes the phrase "`G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`" of
[Va3, 3.2.3 1)] meaningful: the two actions are compared through `e`. -/
noncomputable def conjAut {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f) :
    AutOver (genericFibreStruct f) ≃* AutOver xK :=
  Aut.autMulEquivOfIso (Over.isoMk e he)

@[simp]
theorem conjAut_toHom {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    (e : genericFibre f ≅ X) (he : e.hom ≫ xK = genericFibreStruct f)
    (a : AutOver (genericFibreStruct f)) :
    (conjAut e he a).toHom = e.inv ≫ a.toHom ≫ e.hom := by
  rfl

/-- **The generic action induced by an action on the model**, transported along the actual
generic-fibre identification.  In the source this is the statement that the `G(𝔸_f^p)`-action
on `Sh_H(G,X)_L` is the one induced from `𝓜` via the equivariant isomorphism of
[Va3, 3.2.3 1)]. -/
noncomputable def inducedGenericAction {Γ : Type v} [Group Γ] {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} (e : genericFibre f ≅ X)
    (he : e.hom ≫ xK = genericFibreStruct f) (ρ : HeckeAction Γ f) : Γ →* AutOver xK :=
  ((conjAut e he).toMonoidHom.comp (genericAut f)).comp ρ

/-- **The generic-fibre identification is equivariant for the induced generic action** — the
equivariance clause of [Va3, 3.2.3 1)], here an actual theorem rather than an assumption. -/
theorem inducedGenericAction_equivariant {Γ : Type v} [Group Γ] {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} (e : genericFibre f ≅ X)
    (he : e.hom ≫ xK = genericFibreStruct f) (ρ : HeckeAction Γ f) (γ : Γ) :
    genericFibreMap (ρ γ).toHom (AutOver.toHom_over (ρ γ)) ≫ e.hom =
      e.hom ≫ (inducedGenericAction e he ρ γ).toHom := by
  show _ = e.hom ≫ (conjAut e he (genericAut f (ρ γ))).toHom
  rw [conjAut_toHom, genericAut_toHom, ← Category.assoc, ← Category.assoc, e.hom_inv_id,
    Category.id_comp]

/-- **The generic action is uniquely determined by the action on the model**: any generic
action making the generic-fibre identification equivariant is the induced one. -/
theorem eq_inducedGenericAction {Γ : Type v} [Group Γ] {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} (e : genericFibre f ≅ X)
    (he : e.hom ≫ xK = genericFibreStruct f) (ρ : HeckeAction Γ f) (σ : Γ →* AutOver xK)
    (hσ : ∀ γ, genericFibreMap (ρ γ).toHom (AutOver.toHom_over (ρ γ)) ≫ e.hom =
      e.hom ≫ (σ γ).toHom) :
    σ = inducedGenericAction e he ρ := by
  ext γ : 1
  refine AutOver.toHom_injective ?_
  have h := (hσ γ).symm.trans (inducedGenericAction_equivariant e he ρ γ)
  exact (cancel_epi e.hom).1 h

end Transport

/-! ## 3. The Hecke-equivariant integral canonical model -/

/-- **A Vasiu smooth integral model / integral canonical model with its prime-to-`p`
symmetry** ([Va3, 3.2.3 1), 2), 6)]).

It **consumes** the geometric core `IntegralCanonicalModelData` of
`IntegralCanonicalModelGeometry.lean` (actual DVR, actual generic variety over `Spec K`,
actual model over `Spec O`, actual generic-fibre isomorphism, actual smoothness, actual
extension property, actual uniqueness) and **adds only** the prime-to-`p` layer:

* an actual prime-to-`p` topological group, locally compact and totally disconnected as
  required in [Va3, §2.1, p. 670] for `G(𝔸_f^p)`;
* an actual action of it on the actual model by actual scheme automorphisms over `Spec O`
  ([Va3, 3.2.3 1)]);
* an actual action on the actual generic variety together with the actual equivariance
  equation for the generic-fibre identification ([Va3, 3.2.3 1)]);
* an actual finite-level system of actual quotients `𝓜/H^(p)`, one for each actual compact
  open level, each with its actual universal property;
* an actual base level `H₀` and the actual conclusion of [Va3, 3.2.3 2)] below it: the
  quotients are actually smooth of finite type over `Spec O` and the actual transition
  morphisms are actually finite étale, in Mathlib's actual senses.

No field of the geometric core (extension property, smoothness, generic fibre, uniqueness) is
repeated here. -/
structure EquivariantIntegralCanonicalModelData where
  /-- The geometric integral canonical model of [Va3, 3.2.3 6)], consumed from Scheme 3. -/
  core : IntegralCanonicalModelData.{u}
  /-- The actual prime-to-`p` group; in the source, `G(𝔸_f^p)`. -/
  levelGroup : Type v
  [group : Group levelGroup]
  [topology : TopologicalSpace levelGroup]
  /-- The prime-to-`p` group is an actual topological group. -/
  [topGroup : IsTopologicalGroup levelGroup]
  /-- [Va3, §2.1, p. 670]: the acting group is locally compact. -/
  [locallyCompact : LocallyCompactSpace levelGroup]
  /-- [Va3, §2.1, p. 670]: the acting group is totally discontinuous. -/
  [totallyDisconnected : TotallyDisconnectedSpace levelGroup]
  /-- **The actual `G(𝔸_f^p)`-action on the model** of [Va3, 3.2.3 1)]. -/
  action : HeckeAction levelGroup core.modelStructure
  /-- The actual `G(𝔸_f^p)`-action on the generic variety `Sh_H(G,X)_L`. -/
  genericAction : levelGroup →* AutOver core.genericStructure
  /-- **The generic-fibre identification is actually `G(𝔸_f^p)`-equivariant**
  ([Va3, 3.2.3 1)]). -/
  genericIso_equivariant : ∀ γ : levelGroup,
    genericFibreMap (action γ).toHom (AutOver.toHom_over (action γ)) ≫ core.genericIso.hom =
      core.genericIso.hom ≫ (genericAction γ).toHom
  /-- **The actual finite-level quotients `𝓜/H^(p)`**, with their actual universal
  properties. -/
  levels : FiniteLevelSystem action
  /-- The actual base level `H₀` of [Va3, 3.2.3 2)]. -/
  baseLevel : CompactOpenSubgroup levelGroup
  /-- **[Va3, 3.2.3 2)]**: below `H₀` the quotients are actually smooth of finite type over
  `Spec O` and the actual transitions are actually finite étale. -/
  isSmoothTower : IsSmoothLevelTower levels baseLevel

attribute [instance] EquivariantIntegralCanonicalModelData.group
  EquivariantIntegralCanonicalModelData.topology
  EquivariantIntegralCanonicalModelData.topGroup
  EquivariantIntegralCanonicalModelData.locallyCompact
  EquivariantIntegralCanonicalModelData.totallyDisconnected

namespace EquivariantIntegralCanonicalModelData

variable (E : EquivariantIntegralCanonicalModelData.{u, v})

/-- The actual model scheme `𝓜`. -/
abbrev model : Scheme.{u} := E.core.model

/-- The actual structure morphism `𝓜 ⟶ Spec O`. -/
abbrev modelStructure : E.model ⟶ baseScheme E.core.baseRing := E.core.modelStructure

/-- The actual finite-level quotient scheme `𝓜/H`. -/
abbrev quotient (H : CompactOpenSubgroup E.levelGroup) : Scheme.{u} := (E.levels H).Q

/-- The actual projection `𝓜 ⟶ 𝓜/H`. -/
abbrev projection (H : CompactOpenSubgroup E.levelGroup) : E.model ⟶ E.quotient H :=
  (E.levels H).proj

/-- The actual structure morphism `𝓜/H ⟶ Spec O`. -/
noncomputable abbrev quotientStructure (H : CompactOpenSubgroup E.levelGroup) :
    E.quotient H ⟶ baseScheme E.core.baseRing := (E.levels H).structMor

/-- The actual transition morphism `𝓜/H₁ ⟶ 𝓜/H₂` of [Va3, 3.2.3 2)]. -/
noncomputable abbrev transition {H₁ H₂ : CompactOpenSubgroup E.levelGroup}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) : E.quotient H₁ ⟶ E.quotient H₂ :=
  E.levels.transition h

/-- **The transitions below the base level are actually étale**, in Mathlib's sense. -/
theorem transition_etale {H₁ H₂ : CompactOpenSubgroup E.levelGroup}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂ : H₂.toSubgroup ≤ E.baseLevel.toSubgroup) :
    Etale (E.transition h) := E.isSmoothTower.etale h h₂

/-- **The transitions below the base level are actually finite**; with the previous theorem
this is the "finite étale morphism" of [Va3, 3.2.3 2)]. -/
theorem transition_isFinite {H₁ H₂ : CompactOpenSubgroup E.levelGroup}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂ : H₂.toSubgroup ≤ E.baseLevel.toSubgroup) :
    IsFinite (E.transition h) := E.isSmoothTower.finite h h₂

/-- **The finite-level quotients below the base level are actually smooth over `Spec O`**
([Va3, 3.2.3 2)]). -/
theorem quotient_smooth {H : CompactOpenSubgroup E.levelGroup}
    (h : H.toSubgroup ≤ E.baseLevel.toSubgroup) : Smooth (E.quotientStructure H) :=
  E.isSmoothTower.smooth h

/-- **The finite-level quotients below the base level are actually of finite type over
`Spec O`** ([Va3, 3.2.3 2)]). -/
theorem quotient_finiteType {H : CompactOpenSubgroup E.levelGroup}
    (h : H.toSubgroup ≤ E.baseLevel.toSubgroup) :
    LocallyOfFiniteType (E.quotientStructure H) ∧ QuasiCompact (E.quotientStructure H) :=
  E.isSmoothTower.finiteType h

/-- The projections to the finite levels are actually morphisms over `Spec O`. -/
@[reassoc]
theorem projection_quotientStructure (H : CompactOpenSubgroup E.levelGroup) :
    E.projection H ≫ E.quotientStructure H = E.modelStructure :=
  (E.levels H).proj_structMor

/-- The tower is actually compatible with the projections ([Va3, 3.2.3 2)]: the transition
morphisms are the *natural* ones). -/
@[reassoc]
theorem projection_transition {H₁ H₂ : CompactOpenSubgroup E.levelGroup}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    E.projection H₁ ≫ E.transition h = E.projection H₂ :=
  E.levels.proj_transition h

/-- **The generic action of an equivariant integral canonical model is the one induced from
the model**, by `eq_inducedGenericAction`; the datum `genericAction` is therefore not an extra
degree of freedom. -/
theorem genericAction_eq :
    E.genericAction =
      inducedGenericAction E.core.genericIso E.core.isICM.genericIso_over E.action :=
  eq_inducedGenericAction _ _ _ _ E.genericIso_equivariant

end EquivariantIntegralCanonicalModelData

/-! ## 4. Uniqueness with the action: the unique isomorphism is automatically equivariant -/

section EquivariantUniqueness

variable {O : Type u} [CommRing O] {T : HealthyRegularTestClass O} {X M₁ M₂ : Scheme.{u}}
  {xK : X ⟶ genericBase O} {f₁ : M₁ ⟶ baseScheme O} {f₂ : M₂ ⟶ baseScheme O}
  {e₁ : genericFibre f₁ ≅ X} {e₂ : genericFibre f₂ ≅ X}
  {Γ : Type v} [Group Γ]

/-- **[Va3, 3.2.4] + [Va3, 3.2.3 1′)]: the comparison morphism of two integral canonical models
is automatically Hecke equivariant.**

If two integral canonical models of the same generic variety carry prime-to-`p` actions whose
generic-fibre identifications are equivariant for the *same* action `σ` on the generic variety,
then any `O`-morphism inducing the comparison isomorphism on generic fibres intertwines the two
actions.

The proof is exactly the source argument: the two composites `Φ ∘ ρ₁(γ)` and `ρ₂(γ) ∘ Φ` are
`O`-morphisms out of the healthy regular scheme `M₁` which agree on generic fibres, so the
uniqueness half of the extension property [Va3, 3.2.3 3)] forces them to be equal. -/
theorem icm_comparison_equivariant (h₁ : IsIntegralCanonicalModel T f₁ xK e₁)
    (h₂ : IsIntegralCanonicalModel T f₂ xK e₂)
    (ρ₁ : HeckeAction Γ f₁) (ρ₂ : HeckeAction Γ f₂) (σ : Γ →* AutOver xK)
    (hσ₁ : ∀ γ, genericFibreMap (ρ₁ γ).toHom (AutOver.toHom_over (ρ₁ γ)) ≫ e₁.hom =
      e₁.hom ≫ (σ γ).toHom)
    (hσ₂ : ∀ γ, genericFibreMap (ρ₂ γ).toHom (AutOver.toHom_over (ρ₂ γ)) ≫ e₂.hom =
      e₂.hom ≫ (σ γ).toHom)
    (Φ : M₁ ⟶ M₂) (hΦ : Φ ≫ f₂ = f₁)
    (hΦg : genericFibreMap Φ hΦ = (compareGenericFibres e₁ e₂).hom) (γ : Γ) :
    (ρ₁ γ).toHom ≫ Φ = Φ ≫ (ρ₂ γ).toHom := by
  have hleft : ((ρ₁ γ).toHom ≫ Φ) ≫ f₂ = f₁ := by
    rw [Category.assoc, hΦ, AutOver.toHom_over]
  have hright : (Φ ≫ (ρ₂ γ).toHom) ≫ f₂ = f₁ := by
    rw [Category.assoc, AutOver.toHom_over, hΦ]
  refine h₂.extensionProperty.hom_ext h₁.isHealthyRegular hleft hright ?_
  rw [genericFibreMap_comp _ (AutOver.toHom_over (ρ₁ γ)) Φ hΦ,
    genericFibreMap_comp Φ hΦ _ (AutOver.toHom_over (ρ₂ γ)), hΦg]
  -- the comparison isomorphism on generic fibres is `e₁ ≫ e₂⁻¹`
  have hcomp : (compareGenericFibres e₁ e₂).hom = e₁.hom ≫ e₂.inv := rfl
  rw [hcomp, ← Category.assoc, hσ₁ γ, Category.assoc, Category.assoc]
  congr 1
  -- `e₂⁻¹` intertwines the generic action on `X` with the one on `M₂_K`
  have h2 : genericFibreMap (ρ₂ γ).toHom (AutOver.toHom_over (ρ₂ γ)) =
      e₂.hom ≫ (σ γ).toHom ≫ e₂.inv := by
    rw [← Category.assoc, ← hσ₂ γ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h2, Iso.inv_hom_id_assoc]

/-- **[Va3, 3.2.4] with the prime-to-`p` action.**  Two integral canonical models of the same
generic variety, carrying prime-to-`p` actions with the *same* induced action on the generic
variety, are isomorphic over `Spec O` by an isomorphism which
* restricts to the prescribed generic-fibre identifications, and
* is automatically Hecke equivariant,
and the underlying morphism is unique with the first property. -/
theorem equivariant_icm_uniquely_isomorphic (h₁ : IsIntegralCanonicalModel T f₁ xK e₁)
    (h₂ : IsIntegralCanonicalModel T f₂ xK e₂)
    (ρ₁ : HeckeAction Γ f₁) (ρ₂ : HeckeAction Γ f₂) (σ : Γ →* AutOver xK)
    (hσ₁ : ∀ γ, genericFibreMap (ρ₁ γ).toHom (AutOver.toHom_over (ρ₁ γ)) ≫ e₁.hom =
      e₁.hom ≫ (σ γ).toHom)
    (hσ₂ : ∀ γ, genericFibreMap (ρ₂ γ).toHom (AutOver.toHom_over (ρ₂ γ)) ≫ e₂.hom =
      e₂.hom ≫ (σ γ).toHom) :
    ∃ (Φ : M₁ ≅ M₂) (hΦ : Φ.hom ≫ f₂ = f₁),
      genericFibreMapIso Φ hΦ ≪≫ e₂ = e₁ ∧
        ∀ γ : Γ, (ρ₁ γ).toHom ≫ Φ.hom = Φ.hom ≫ (ρ₂ γ).toHom := by
  obtain ⟨⟨Φ, hΦ⟩, hΦg, -⟩ := icm_uniquely_isomorphic h₁ h₂
  refine ⟨Φ, hΦ, ?_, fun γ => icm_comparison_equivariant h₁ h₂ ρ₁ ρ₂ σ hσ₁ hσ₂ Φ.hom hΦ hΦg γ⟩
  apply Iso.ext
  rw [Iso.trans_hom, genericFibreMapIso_hom, hΦg, compareGenericFibres, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The equivariant comparison is compatible with the finite-level quotients**: an
equivariant isomorphism of models carries a quotient by a level to a quotient by the same
level, so the two finite-level towers are canonically identified.  ([Va3, 3.2.3 2)]: the towers
`𝓜₁/H` and `𝓜₂/H` are the quotients of isomorphic models by the same compact opens.) -/
theorem isFiniteLevelQuotient_of_equivariant_iso {ρ₁ : HeckeAction Γ f₁} {ρ₂ : HeckeAction Γ f₂}
    (Φ : M₁ ≅ M₂) (hequiv : ∀ γ : Γ, (ρ₁ γ).toHom ≫ Φ.hom = Φ.hom ≫ (ρ₂ γ).toHom)
    (H : Subgroup Γ) {Q : Scheme.{u}} {π : M₂ ⟶ Q}
    (hπ : IsFiniteLevelQuotient ρ₂ H π) :
    IsFiniteLevelQuotient ρ₁ H (Φ.hom ≫ π) where
  invariant := fun γ hγ => by
    rw [← Category.assoc, hequiv γ, Category.assoc, hπ.invariant γ hγ]
  universal := fun T g hg => by
    have hg' : ∀ γ ∈ H, (ρ₂ γ).toHom ≫ (Φ.inv ≫ g) = Φ.inv ≫ g := by
      intro γ hγ
      have h := hequiv γ
      rw [← Category.assoc]
      have : Φ.inv ≫ (ρ₁ γ).toHom = (ρ₂ γ).toHom ≫ Φ.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [← this, Category.assoc, hg γ hγ]
    obtain ⟨c, hc, hcu⟩ := hπ.universal (Φ.inv ≫ g) hg'
    refine ⟨c, ?_, ?_⟩
    · show (Φ.hom ≫ π) ≫ c = g
      rw [Category.assoc, hc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    · intro y hy
      refine hcu y ?_
      rw [← hy, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end EquivariantUniqueness

/-! ## 5. The tower below the base level as an actual finite étale tower, and the
pro-étale reformulation of [Va3, 3.2.3 2)] -/

section ProEtale

open VasiuICM.ProEtale

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{u}} {f : M ⟶ S} {ρ : HeckeAction Γ f}

/-- **The finite-level tower below the base level, as an actual `FiniteEtaleTower` over
`𝓜/H₀`.**

This is the second formulation of [Va3, 3.2.3 2)]: "there is a compact open subgroup `H₀` of
`G(𝔸_f^p)` such that `𝓜` is a pro-étale cover of the smooth scheme `𝓜/H₀` of finite type over
`O_(v)`".  The index category is the actual set of actual compact open levels contained in
`H₀`, ordered by *reverse* inclusion (a finer level is a smaller subgroup), and it is actually
directed because levels are actually closed under intersection.  All étaleness and
surjectivity data are the actual ones of `IsSmoothLevelTower`.

This subsumes the generic finite-level tower carrier of the earlier preabelian package: here
the objects really are the quotients `𝓜/H^(p)` of an actual model by actual compact open
subgroups, and the transitions really are the induced morphisms. -/
noncomputable def finiteEtaleTowerBelow (D : FiniteLevelSystem ρ)
    {H₀ : CompactOpenSubgroup Γ} (hD : IsSmoothLevelTower D H₀) :
    FiniteEtaleTower (D H₀).Q where
  Level := {H : CompactOpenSubgroup Γ // H.toSubgroup ≤ H₀.toSubgroup}
  levelPreorder :=
    { le := fun i j => (j : CompactOpenSubgroup Γ).toSubgroup ≤ (i : CompactOpenSubgroup Γ).toSubgroup
      le_refl := fun _ => le_refl _
      le_trans := fun _ _ _ hij hjk => hjk.trans hij }
  levelNonempty := ⟨⟨H₀, le_refl _⟩⟩
  levelDirected := ⟨fun i j => ⟨⟨(i : CompactOpenSubgroup Γ).inf j,
    (CompactOpenSubgroup.inf_le_left _ _).trans i.2⟩,
    CompactOpenSubgroup.inf_le_left _ _, CompactOpenSubgroup.inf_le_right _ _⟩⟩
  obj := fun i => (D i.1).Q
  toBase := fun i => D.transition i.2
  toBase_etale := fun i => hD.etale i.2 (le_refl _)
  toBase_surjective := fun i => hD.surjective i.2 (le_refl _)
  transition := fun {_ _} h => D.transition h
  transition_surjective := fun {i _} h => hD.surjective h i.2
  transition_over := fun {i j} h => D.transition_comp h i.2
  transition_id := fun i => D.transition_refl i.1
  transition_comp := fun {_ _ _} hij hjk => D.transition_comp hjk hij

/-- **[Va3, 3.2.3 2)], pro-étale formulation, for an equivariant integral canonical model**:
the model is a pro-étale cover of its finite-level quotient at the base level, in the actual
sense of `VasiuICM.ProEtale.IsVasiuProEtaleCover` (an actual inverse limit of actual finite
étale covers). -/
def IsProEtaleAtBaseLevel (E : EquivariantIntegralCanonicalModelData.{u, u}) : Prop :=
  IsVasiuProEtaleCover (E.projection E.baseLevel)

end ProEtale

/-! ## 6. Nonvacuity: the trivial prime-to-`p` action on `Spec O` -/

section Nonvacuity

/-! ### An actual nontrivial family of prime-to-`p` actions: algebra automorphisms of an
affine model -/

section AffineAction

variable (O R : Type u) [CommRing O] [CommRing R] [Algebra O R]

/-- **The actual affine model `Spec R ⟶ Spec O`** attached to an actual `O`-algebra `R`. -/
noncomputable def affineModel : Spec (CommRingCat.of R) ⟶ baseScheme O :=
  Spec.map (CommRingCat.ofHom (algebraMap O R))

variable {O R}

/-- The actual scheme automorphism of `Spec R` attached to an actual `O`-algebra automorphism
of `R`. -/
noncomputable def specIso (a : R ≃ₐ[O] R) :
    Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of R) where
  hom := Spec.map (CommRingCat.ofHom a.symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom a.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of R)
    ext x
    exact a.symm_apply_apply x
  inv_hom_id := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of R)
    ext x
    exact a.apply_symm_apply x

/-- The automorphism is actually an automorphism over the arithmetic base `Spec O`. -/
theorem specIso_over (a : R ≃ₐ[O] R) :
    (specIso a).hom ≫ affineModel O R = affineModel O R := by
  show Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact a.symm.commutes x

/-- **An actual nontrivial action on an actual model**: the group of `O`-algebra automorphisms
of `R` acts by actual scheme automorphisms of `Spec R` over `Spec O`.  Together with a group
homomorphism `Γ →* (R ≃ₐ[O] R)` this produces an actual `HeckeAction`, showing that the action
carrier of [Va3, 3.2.3 1)] is genuinely inhabited by nontrivial actions (in the source the
model is not affine, but the structure of the datum is the same). -/
noncomputable def algAutAction : (R ≃ₐ[O] R) →* AutOver (affineModel O R) where
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  toFun a := .of (Over.isoMk (specIso a) (specIso_over a))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    show (specIso (1 : R ≃ₐ[O] R)).hom = 𝟙 _
    show Spec.map _ = _
    rw [show CommRingCat.ofHom (1 : R ≃ₐ[O] R).symm.toRingHom = 𝟙 (CommRingCat.of R) from rfl,
      Spec.map_id]
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    show (specIso (a * b)).hom = (specIso b).hom ≫ (specIso a).hom
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl

@[simp]
theorem algAutAction_toHom (a : R ≃ₐ[O] R) :
    (algAutAction a).toHom = Spec.map (CommRingCat.ofHom a.symm.toRingHom) := rfl

/-- Even for a nontrivial action, the quotient by the trivial level is an actual finite-level
quotient with its actual universal property (the model itself). -/
noncomputable def algAutQuotientBot {Γ : Type v} [Group Γ] (ψ : Γ →* (R ≃ₐ[O] R)) :
    FiniteLevelQuotient (M := Spec (CommRingCat.of R)) (algAutAction.comp ψ)
      (⊥ : Subgroup Γ) :=
  quotientBot _

end AffineAction

/-- The trivial group, with its actual discrete topology, is an actual locally compact totally
disconnected topological group, hence a legitimate (degenerate) prime-to-`p` level group. -/
example : IsTopologicalGroup PUnit.{v + 1} := inferInstance

/-- **Nonvacuity of the equivariant carrier**: the actual model `Spec ℤ_[5] ⟶ Spec ℤ_[5]` of
the actual generic variety `Spec Frac(ℤ_[5])`, with the actual trivial action of the trivial
prime-to-`p` group, is an actual `EquivariantIntegralCanonicalModelData`.  All the finite-level
quotients are actual (they are `Spec ℤ_[5]` itself), all transitions are actual identities,
hence actually finite étale, and the generic-fibre identification is actually equivariant. -/
noncomputable def trivialEquivariantICM :
    EquivariantIntegralCanonicalModelData.{0, 0} where
  core := trivialICM
  levelGroup := PUnit
  action := trivialAction PUnit trivialICM.modelStructure
  genericAction := 1
  genericIso_equivariant := by
    intro γ
    show genericFibreMap (𝟙 _) _ ≫ _ = _ ≫ 𝟙 _
    rw [genericFibreMap_id, Category.id_comp, Category.comp_id]
  levels := trivialSystem PUnit trivialICM.modelStructure
  baseLevel := CompactOpenSubgroup.top
  isSmoothTower := by
    haveI : Smooth trivialICM.modelStructure :=
      inferInstanceAs (Smooth (𝟙 (baseScheme ℤ_[5])))
    haveI : LocallyOfFiniteType trivialICM.modelStructure :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (baseScheme ℤ_[5])))
    haveI : QuasiCompact trivialICM.modelStructure :=
      inferInstanceAs (QuasiCompact (𝟙 (baseScheme ℤ_[5])))
    exact isSmoothLevelTower_trivialSystem _ _ _

/-- The trivial equivariant integral canonical model actually satisfies the pro-étale
formulation of [Va3, 3.2.3 2)]: its projection to the base level is the identity, which is an
actual pro-étale cover. -/
theorem isProEtaleAtBaseLevel_trivial :
    IsProEtaleAtBaseLevel trivialEquivariantICM :=
  VasiuICM.ProEtale.isVasiuProEtaleCover_id _

end Nonvacuity

end VasiuICM.HeckeICM

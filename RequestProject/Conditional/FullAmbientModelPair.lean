import RequestProject.Conditional.FullPrimeToPCanonicalModel
import RequestProject.Conditional.FullPrimeToPFinitePresentation

/-!
# The ambient **pair** `(𝓜 , 𝓜/H₀)` of [Va3, 3.2.3 2)] and [Va3, 6.2.3]

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): an integral model of `Sh_H(G,X)` over `O` is
  a **faithfully flat** scheme `𝓜` over `O` together with a
  `G(𝔸_f^p)`-continuous action and a `G(𝔸_f^p)`-equivariant isomorphism
  `𝓜_L ⥲ Sh_H(G,X)_L`.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): `𝓜` is *smooth* if there is a compact open
  subgroup `H₀` of `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of compact
  open subgroups of `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale
  morphism **between smooth schemes of finite type over `O`**; equivalently `𝓜`
  is a **pro-étale cover of the smooth scheme `𝓜/H₀` of finite type over `O`**.
* `Va3_src/Va3_2003.tex`, 3.2.3 3), 6): the extension property (EP), and
  "smooth integral model + EP = integral canonical model".
* `Va3_src/Va3_2003.tex`, proof of Lemma 6.2.3: `𝒞_p` is *regular formally
  smooth*, has the **EP**, carries a continuous `ℋ`-action, and there is a
  compact open `ℋ₀ ⊆ ℋ` such that `𝒞_p` is a pro-étale cover of the **smooth
  quasi-compact** scheme `𝒞_p/ℋ₀`.

## Why this module exists

The source never attaches its two groups of properties to one object.  It
attaches

* to the **full** object `𝓜`: faithful flatness, the prime-to-`p` action, the
  generic identification, the extension property, the projective-limit /
  pro-étale structure and (in 6.2.3) quasi-compactness over the arithmetic base;
* to a **finite compact-open quotient** `𝓜/H₀`: Mathlib's `Smooth`, local finite
  type, quasi-compactness, and the finite-étale transitions of the tower
  below `H₀`.

`FullAmbientPair` is the smallest interface carrying exactly that split: a full
prime-to-`p` object together with its distinguished compact-open base level, so
that both halves are available *as different objects* with a single explicit
bridge, the quotient projection `𝓜 ⟶ 𝓜/H₀`.

Nothing here is assumed twice.  The pair is a `FullPrimeToPICM` carrier plus the
source's generic identification [Va3, 3.2.3 1)]; every clause listed below —
the full-object predicate `ICMGeometry.IsFullPrimeToPCanonicalModel`, and the
finite-level `Smooth`, `LocallyOfFiniteType`, `QuasiCompact`, `Surjective`,
finite-étale transition data and pro-étale bridge — is **derived**.

## Contents

* `FullHeckeICM.FullAmbientPair` — the interface;
* full side: `isFullPrimeToPCanonicalModel`, `full_flat`, `full_surjective`,
  `full_quasiCompact`, `full_extensionProperty`, `fullAction`;
* finite side: `finite_smooth`, `finite_locallyOfFiniteType`,
  `finite_quasiCompact`, `finite_surjective`, `finite_isHealthyRegular`,
  `transition_finiteEtale`;
* bridge: `projection_structMor`, `projection_invariant`,
  `projection_isQuotient`, `projection_universal`, `projection_isProEtale`,
  `proEtaleCoverOfSmoothQuasiCompact` — the exact sentence of [Va3, 6.2.3];
* guard: `not_smooth_fullStruct` — the finite-side properties may **not** be
  transported to the full side.
-/

noncomputable section

namespace VasiuICM

namespace FullHeckeICM

open CategoryTheory AlgebraicGeometry
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

/-- **The ambient pair `(𝓜 , 𝓜/H₀)` of [Va3, 3.2.3 1), 2)].**

`full` is the full prime-to-`p` object `𝓜` with its action, its tower of
compact-open quotients, its distinguished base level `H₀` and its level-wise
extension clause; `genericIso` is the source's own generic identification
`𝓜_K ⥲ Sh` of [Va3, 3.2.3 1)], over `Spec K`.

The *finite* member of the pair is not a second assumption: it is the quotient
`𝓜/H₀` supplied by the carrier's finite-level system, and all of its
finite-type geometry is derived below. -/
structure FullAmbientPair (Γ : Type) [Group Γ] [TopologicalSpace Γ] (O : Type) [CommRing O]
    (T : HealthyRegularTestClass O) (V : Scheme.{0}) (xK : V ⟶ genericBase O) where
  /-- [Va3, §2.1]: the acting prime-to-`p` group is a topological group. -/
  [topGroup : IsTopologicalGroup Γ]
  /-- The full prime-to-`p` object `𝓜` of [Va3, 3.2.3 1), 2)], with its
  prime-to-`p` action, its compact-open tower and its base level `H₀`. -/
  full : FullPrimeToPICM Γ O T
  /-- **The compact open subgroup `H₀`** at which the finite member of the pair
  is taken ([Va3, 3.2.3 2)], [Va3, 6.2.3]'s `ℋ₀`).  It is not required to be the
  carrier's own base level: any compact open level below it carries the same
  finite-type geometry, and the live production takes a strictly finer one. -/
  level : CompactOpenSubgroup Γ
  /-- `H₀` lies below the carrier's base level, where [Va3, 3.2.3 2)] puts the
  smooth finite-type geometry. -/
  level_le : level.toSubgroup ≤ full.baseLevel.toSubgroup
  /-- [Va3, 3.2.3 1)]: the generic identification `𝓜_K ⥲ Sh`. -/
  genericIso : genericFibre full.modelStructure ≅ V
  /-- [Va3, 3.2.3 1)]: the generic identification is an isomorphism of
  `K`-schemes. -/
  genericIso_over : genericIso.hom ≫ xK = genericFibreStruct full.modelStructure

namespace FullAmbientPair

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {O : Type} [CommRing O]
  {T : HealthyRegularTestClass O} {V : Scheme.{0}} {xK : V ⟶ genericBase O}
  (P : FullAmbientPair Γ O T V xK)

/-! ## The full member `𝓜` -/

/-- The full prime-to-`p` object `𝓜` itself ([Va3, 3.2.3 1)]). -/
abbrev fullModel : Scheme.{0} := P.full.model

/-- The structure morphism `𝓜 ⟶ Spec O` of the full object. -/
abbrev fullStruct : P.fullModel ⟶ baseScheme O := P.full.modelStructure

/-- [Va3, 3.2.3 1)]: the prime-to-`p` Hecke action on the **full** object.  It
is the full object, not a finite level, that carries the whole
`G(𝔸_f^p)`-action. -/
abbrev fullAction : HeckeAction Γ P.fullStruct := P.full.action

/-- **The full member satisfies the source-faithful full-object predicate**
([Va3, 3.2.3 1), 3), 6)]): faithfully flat, quasi-compact over the arithmetic
base, generically identified with `Sh`, and with the extension property.

No Mathlib `Smooth` and no `LocallyOfFinitePresentation` is involved. -/
theorem isFullPrimeToPCanonicalModel :
    IsFullPrimeToPCanonicalModel T P.fullStruct xK P.genericIso :=
  letI := P.topGroup
  P.full.isFullPrimeToPCanonicalModel xK P.genericIso P.genericIso_over

/-- [Va3, 3.2.3 1)]: the full object is flat over `Spec O`. -/
theorem full_flat : Flat P.fullStruct := P.full.model_flat

/-- [Va3, 3.2.3 1)]: the full object is surjective onto `Spec O`. -/
theorem full_surjective : Surjective P.fullStruct := P.full.model_surjective

/-- [Va3, 6.2.3]: the full object is quasi-compact over its arithmetic base. -/
theorem full_quasiCompact : QuasiCompact P.fullStruct :=
  letI := P.topGroup
  P.full.quasiCompact_model

/-- [Va3, 3.2.3 3)]: the full object has the extension property. -/
theorem full_extensionProperty : HasExtensionProperty T P.fullStruct :=
  P.full.model_extensionProperty

/-! ## The finite member `𝓜/H₀` -/

/-- The distinguished compact open subgroup `H₀` of [Va3, 3.2.3 2)]. -/
abbrev baseLevel : CompactOpenSubgroup Γ := P.level

/-- The quotient datum `𝓜/H₀` — the quotient scheme together with its universal
property ([Va3, 3.2.3 2)]). -/
abbrev finiteQuotient : FiniteLevelQuotient P.fullAction P.baseLevel.toSubgroup :=
  P.full.levels P.level

/-- **The finite member of the pair**, the compact-open quotient `𝓜/H₀`. -/
abbrev finiteModel : Scheme.{0} := P.finiteQuotient.Q

/-- The structure morphism `𝓜/H₀ ⟶ Spec O` of the finite member. -/
abbrev finiteStruct : P.finiteModel ⟶ baseScheme O := P.finiteQuotient.structMor

/-- **[Va3, 3.2.3 2)]: the finite member is smooth over `Spec O`.**  This is
where, and only where, Mathlib's `Smooth` belongs. -/
theorem finite_smooth : Smooth P.finiteStruct := P.full.quotient_smooth P.level_le

/-- [Va3, 3.2.3 2)]: the finite member is locally of finite type over
`Spec O`. -/
theorem finite_locallyOfFiniteType : LocallyOfFiniteType P.finiteStruct :=
  P.full.isSmoothTower.locallyOfFiniteType P.level_le

/-- [Va3, 3.2.3 2)] / [Va3, 6.2.3]: the finite member is quasi-compact over
`Spec O`; with the previous theorem, it is of finite type. -/
theorem finite_quasiCompact : QuasiCompact P.finiteStruct :=
  P.full.isSmoothTower.quasiCompact P.level_le

/-- The finite member is surjective onto `Spec O`, the full object's
surjectivity factoring through it. -/
theorem finite_surjective : Surjective P.finiteStruct :=
  P.full.quotient_surjective P.level

/-- [Va3, 3.2.2 1)], [Pur, Prop. 4.1] (Faltings): the finite member is an admissible
healthy regular test scheme.  This is what a finite level may be used *for*; it
is not the statement that a finite level *has* the extension property. -/
theorem finite_isHealthyRegular : T.IsHealthyRegular P.finiteStruct :=
  P.full.level_isHealthyRegular P.level_le

/-- **[Va3, 3.2.3 2)]: the finite-étale transition data below `H₀`.**  For an
inclusion `H₂ ⊆ H₁ ⊆ H₀` of compact open levels the transition
`𝓜/H₂ ⟶ 𝓜/H₁` is finite, étale and surjective, and both of its ends are smooth
of finite type over `Spec O`. -/
theorem transition_finiteEtale {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₂.toSubgroup ≤ H₁.toSubgroup) (h₁ : H₁.toSubgroup ≤ P.full.baseLevel.toSubgroup) :
    Etale (P.full.levels.transition h) ∧ IsFinite (P.full.levels.transition h) ∧
      Surjective (P.full.levels.transition h) ∧
      Smooth (P.full.levels H₁).structMor ∧ Smooth (P.full.levels H₂).structMor :=
  ⟨P.full.isSmoothTower.etale h h₁, P.full.isSmoothTower.finite h h₁,
    P.full.isSmoothTower.surjective h h₁, P.full.quotient_smooth h₁,
    P.full.quotient_smooth (h.trans h₁)⟩

/-! ## The bridge: the quotient projection `𝓜 ⟶ 𝓜/H₀` -/

/-- **The bridge of the pair**: the quotient projection `𝓜 ⟶ 𝓜/H₀`
([Va3, 3.2.3 2)]). -/
abbrev projection : P.fullModel ⟶ P.finiteModel := P.finiteQuotient.proj

/-- The projection is a morphism over the arithmetic base. -/
@[reassoc]
theorem projection_structMor : P.projection ≫ P.finiteStruct = P.fullStruct :=
  P.finiteQuotient.proj_structMor

/-- The projection is invariant under the compact open subgroup `H₀`
([Va3, 3.2.3 2)]). -/
theorem projection_invariant (g : Γ) (hg : g ∈ P.baseLevel.toSubgroup) :
    (P.fullAction g).toHom ≫ P.projection = P.projection :=
  P.finiteQuotient.isQuotient.invariant g hg

/-- **The finite member really is the quotient**: the projection carries the
universal property of `𝓜/H₀` ([Va3, 3.2.3 2)], [Va3, 3.4.5]).  No separate
"comparison isomorphism" is needed anywhere: this universal property is the
comparison. -/
theorem projection_isQuotient :
    IsFiniteLevelQuotient P.fullAction P.baseLevel.toSubgroup P.projection :=
  P.finiteQuotient.isQuotient

/-- The universal property in usable form: an `H₀`-invariant morphism out of the
full object factors uniquely through the finite member. -/
theorem projection_universal {Z : Scheme.{0}} (g : P.fullModel ⟶ Z)
    (hg : ∀ γ ∈ P.baseLevel.toSubgroup, (P.fullAction γ).toHom ≫ g = g) :
    ∃! h : P.finiteModel ⟶ Z, P.projection ≫ h = g :=
  P.finiteQuotient.isQuotient.universal g hg

/-- [Va3, 3.2.3 2)]: the projection is a Vasiu pro-étale cover. -/
theorem projection_isProEtale (h : P.level = P.full.baseLevel) :
    ProEtale.IsVasiuProEtaleCover P.projection := by
  have hpro := P.full.isProEtaleAtBaseLevel
  rw [← h] at hpro
  exact hpro

/-- **The exact sentence of [Va3, 6.2.3] about the ambient object**: `𝓜` is a
pro-étale cover of the **smooth quasi-compact** scheme `𝓜/H₀`, and it is the
quotient `𝓜/H₀`, not `𝓜`, that is smooth and of finite type.

This is the clause that the production's compact-quotient smoothness consumer
must be fed with; it is a theorem of the pair and costs no `Smooth 𝓜`. -/
theorem proEtaleCoverOfSmoothQuasiCompact (h : P.level = P.full.baseLevel) :
    ProEtale.IsVasiuProEtaleCover P.projection ∧ Smooth P.finiteStruct ∧
      QuasiCompact P.finiteStruct ∧ LocallyOfFiniteType P.finiteStruct ∧
      P.projection ≫ P.finiteStruct = P.fullStruct :=
  ⟨P.projection_isProEtale h, P.finite_smooth, P.finite_quasiCompact,
    P.finite_locallyOfFiniteType, P.projection_structMor⟩

/-! ## Descent of the prime-to-`p` action along the bridge -/

/-- **The action of a normalising element descends to the finite member**
([Va3, 3.2.3 1), 2)]).

If `γ` conjugates `H₀` into itself then `γ` acting on `𝓜`, followed by the
projection, is `H₀`-invariant, so it factors through `𝓜/H₀`.  This is the
source's own reason why the finite levels carry a Hecke action; **no extension
property and no smoothness is used** — only the universal property of the
quotient. -/
noncomputable def descend (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup) :
    P.finiteModel ⟶ P.finiteModel :=
  P.projection_isQuotient.desc ((P.fullAction γ).toHom ≫ P.projection) (by
    intro h hh
    have hmul : (P.fullAction h).toHom ≫ (P.fullAction γ).toHom =
        (P.fullAction γ).toHom ≫ (P.fullAction (γ * h * γ⁻¹)).toHom := by
      rw [← AutOver.toHom_mul, ← AutOver.toHom_mul, ← map_mul, ← map_mul]
      congr 2
      group
    rw [← Category.assoc, hmul, Category.assoc, P.projection_invariant _ (hγ h hh)])

/-- The defining property of the descended morphism: it commutes with the
bridge. -/
@[reassoc]
theorem projection_descend (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup) :
    P.projection ≫ P.descend γ hγ = (P.fullAction γ).toHom ≫ P.projection :=
  P.projection_isQuotient.proj_desc _ _

/-- The descended morphism is a morphism over the arithmetic base. -/
@[reassoc]
theorem descend_over (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup) :
    P.descend γ hγ ≫ P.finiteStruct = P.finiteStruct := by
  refine P.projection_isQuotient.hom_ext ?_
  rw [← Category.assoc, P.projection_descend γ hγ, Category.assoc, P.projection_structMor,
    AutOver.toHom_over]

/-- **Uniqueness of the descended morphism**: nothing else commutes with the
bridge. -/
theorem descend_unique (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup)
    {a : P.finiteModel ⟶ P.finiteModel}
    (ha : P.projection ≫ a = (P.fullAction γ).toHom ≫ P.projection) :
    a = P.descend γ hγ :=
  P.projection_isQuotient.hom_ext (by rw [ha, P.projection_descend γ hγ])

/-- The descended morphisms of `γ` and of `γ⁻¹` are mutually inverse. -/
theorem descend_comp_inv (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup)
    (hγ' : ∀ h ∈ P.baseLevel.toSubgroup, γ⁻¹ * h * γ⁻¹⁻¹ ∈ P.baseLevel.toSubgroup) :
    P.descend γ hγ ≫ P.descend γ⁻¹ hγ' = 𝟙 P.finiteModel := by
  refine P.projection_isQuotient.hom_ext ?_
  rw [← Category.assoc, P.projection_descend γ hγ, Category.assoc,
    P.projection_descend γ⁻¹ hγ', ← Category.assoc, Category.comp_id]
  rw [← AutOver.toHom_mul, ← map_mul, inv_mul_cancel, map_one, AutOver.toHom_one,
    Category.id_comp]

/-- **The finite member carries the action of the normaliser of `H₀`**: for `γ`
normalising `H₀` the descended morphism is an automorphism of `𝓜/H₀` over the
arithmetic base, compatible with the action on `𝓜` through the bridge.

This is the exact compatibility the production needs between the prime-to-`p`
action on the full member and the finite member, and it costs neither the
extension property of a finite level nor smoothness of the full object. -/
noncomputable def descendedAutOver (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup)
    (hγ' : ∀ h ∈ P.baseLevel.toSubgroup, γ⁻¹ * h * γ⁻¹⁻¹ ∈ P.baseLevel.toSubgroup) :
    AutOver P.finiteStruct :=
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  .of
  { hom := Over.homMk (P.descend γ hγ) (P.descend_over γ hγ)
    inv := Over.homMk (P.descend γ⁻¹ hγ') (P.descend_over γ⁻¹ hγ')
    hom_inv_id := by
      apply Over.OverMorphism.ext
      simpa using! P.descend_comp_inv γ hγ hγ'
    inv_hom_id := by
      apply Over.OverMorphism.ext
      simpa using! P.descend_comp_inv γ⁻¹ hγ' (by simpa using! hγ) }

/-- The descended automorphism is compatible with the action on the full member
through the bridge. -/
theorem projection_descendedAutOver (γ : Γ)
    (hγ : ∀ h ∈ P.baseLevel.toSubgroup, γ * h * γ⁻¹ ∈ P.baseLevel.toSubgroup)
    (hγ' : ∀ h ∈ P.baseLevel.toSubgroup, γ⁻¹ * h * γ⁻¹⁻¹ ∈ P.baseLevel.toSubgroup) :
    P.projection ≫ (P.descendedAutOver γ hγ hγ').toHom =
      (P.fullAction γ).toHom ≫ P.projection :=
  P.projection_descend γ hγ

/-! ## What of the extension property transfers to the finite member -/

/-- **The existence half of the extension property transfers from `𝓜` to
`𝓜/H₀`, conditionally on generic liftability along the bridge.**

[Va3, 3.2.3 3)] gives the EP to the full object only, and a finite compact-open
quotient does **not** inherit it (for the modular tower
`StandardModularLevelThreeNoExtensionProperty` refutes it at the level-three
level).  What *does* transfer, with no further input, is the **existence** half,
as soon as the test `K`-morphism into `(𝓜/H₀)_K` lifts to `𝓜_K`: extend the lift
by the EP of the full object and push it down through the bridge.

The hypothesis `hlift` is exactly where the failure sits: it is the statement
that the level structure carried by the test scheme lifts to the full
prime-to-`p` level, and it is false at too coarse a level.  So this theorem
localises the remaining gap precisely: the uniqueness half (schematic density of
the generic fibre in the finite member) and the liftability of test maps. -/
theorem exists_extension_finite_of_full
    (hlift : ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ u : genericFibre fY ⟶ genericFibre P.finiteStruct,
        u ≫ genericFibreStruct P.finiteStruct = genericFibreStruct fY →
        ∃ ut : genericFibre fY ⟶ genericFibre P.fullStruct,
          ut ≫ genericFibreStruct P.fullStruct = genericFibreStruct fY ∧
            ut ≫ genericFibreMap P.projection P.projection_structMor = u)
    ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme O) (hY : T.IsHealthyRegular fY)
    (u : genericFibre fY ⟶ genericFibre P.finiteStruct)
    (hu : u ≫ genericFibreStruct P.finiteStruct = genericFibreStruct fY) :
    ∃ (v : Y ⟶ P.finiteModel) (hv : v ≫ P.finiteStruct = fY), genericFibreMap v hv = u := by
  obtain ⟨ut, hut, hproj⟩ := hlift fY hY u hu
  obtain ⟨w, hw, hwu⟩ := P.full_extensionProperty.exists_extension fY hY ut hut
  refine ⟨w ≫ P.projection, by rw [Category.assoc, P.projection_structMor, hw], ?_⟩
  rw [genericFibreMap_comp w hw P.projection P.projection_structMor, hwu, hproj]

/-! ## The guard: the two halves must not be confused -/

/-- **The finite-side properties may not be transported to the full side.**

If every compact open level below `H₀` moves the model — i.e. the prime-to-`p`
action is non-discrete — then the full member is *not* Mathlib smooth, even
though the finite member is (`finite_smooth`).  This is the permanent reason the
pair cannot be collapsed to a single object. -/
theorem not_smooth_fullStruct [IsNoetherianRing O]
    (hne : ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ P.full.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (P.fullAction h).toHom ≠ 𝟙 P.fullModel) :
    ¬ Smooth P.fullStruct :=
  letI := P.topGroup
  fun hsm => FullPrimeToPICM.not_smooth_model P.full hne hsm

end FullAmbientPair

end FullHeckeICM

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.FullHeckeICM.FullAmbientPair.isFullPrimeToPCanonicalModel
#print axioms VasiuICM.FullHeckeICM.FullAmbientPair.proEtaleCoverOfSmoothQuasiCompact
#print axioms VasiuICM.FullHeckeICM.FullAmbientPair.projection_isQuotient
#print axioms VasiuICM.FullHeckeICM.FullAmbientPair.descendedAutOver
#print axioms VasiuICM.FullHeckeICM.FullAmbientPair.projection_descendedAutOver
#print axioms VasiuICM.FullHeckeICM.FullAmbientPair.exists_extension_finite_of_full

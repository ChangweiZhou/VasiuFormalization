import RequestProject.Conditional.HealthyRegularGenericActionExtension
import RequestProject.Conditional.AllLevelCoverWithEP

/-!
# The all-level object carrying the genuine prime-to-`p` action

Iteration 4, lane T, step T2 (see `docs/ITERATION_04_LOG.md`).

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1)–3): the integral canonical model `𝓜` is an all-level
  object with a continuous `G(𝔸_f^p)`-action, its finite levels are the quotients `𝓜/H`,
  and `𝓜` (not `𝓜/H`) has the extension property.
* `Va3_src/Va3_2003.tex`, proof of Lemma 6.2.3: the component `𝒞_p` and its translates live
  in the all-level object; the finite level is reached as a quotient.

## Why

After T1, the Va3 6.2.3 component step still builds the integral prime-to-`p` action on the
**finite** ambient model `M` by extending a generic action through the finite-level extension
property (`Va3FiniteAdelicMapCompatibility.baseIntegralAction`, which consumes
`BaseFiniteLevelEP`).  That is the wrong level twice over:

* the finite level does not have the extension property;
* the natural Hecke action of `G(𝔸_f^p)` does not exist on `M = 𝓜/K`: an element `g` only
  maps `𝓜/K` to `𝓜/gKg⁻¹`.  On `M` itself only the normalizer of `K` acts.

This module supplies the source-faithful replacement.

* `AllLevelHeckeSource`: an all-level object `𝓜 → M` that is healthy regular with the
  extension property, carries a generic `Γ`-action, and has `M` as its quotient by a level `K`.
* `AllLevelHeckeSource.action`: the integral `Γ`-action on `𝓜`, **derived** from the generic
  one by the all-level extension property (`extendGenericActionOfHealthyRegular`).
* `IsFiniteLevelQuotient.normalizerAction`: for any quotient `𝓜 → 𝓜/K`, the normalizer of `K`
  acts on `𝓜/K`, and `π` is equivariant (`proj_normalizerAction`).  Pure descent through the
  quotient's universal property; no extension property.
* `AllLevelHeckeSource.finiteAction`: hence the normalizer of the level acts integrally on the
  finite model `M`, with no finite-level extension property.
-/

noncomputable section

namespace VasiuICM

open CategoryTheory AlgebraicGeometry

universe u v

namespace FiniteLevel

namespace IsFiniteLevelQuotient

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  {ρ : HeckeAction Γ f} {K : Subgroup Γ} {Q : Scheme.{u}} {π : M ⟶ Q}

/-- For `g` normalizing the level, `g ≫ π` is level-invariant. -/
theorem translate_invariant (h : IsFiniteLevelQuotient ρ K π)
    (g : (Subgroup.normalizer (K : Set Γ))) :
    ∀ k ∈ K, (ρ k).toHom ≫ (ρ g.1).toHom ≫ π = (ρ g.1).toHom ≫ π := by
  intro k hk
  have hconj : g.1 * k * g.1⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp g.2 k).mp hk
  have hk' : g.1 * k = (g.1 * k * g.1⁻¹) * g.1 := by group
  have e1 : (ρ k).toHom ≫ (ρ g.1).toHom = (ρ (g.1 * k)).toHom := by
    rw [map_mul, AutOver.toHom_mul]
  have e2 : (ρ ((g.1 * k * g.1⁻¹) * g.1)).toHom =
      (ρ g.1).toHom ≫ (ρ (g.1 * k * g.1⁻¹)).toHom := by
    rw [map_mul, AutOver.toHom_mul]
  rw [← Category.assoc, e1, hk', e2, Category.assoc, h.invariant _ hconj]

/-- The map `𝓜/K ⟶ 𝓜/K` induced by an element of the normalizer of `K`. -/
def normalizerMap (h : IsFiniteLevelQuotient ρ K π)
    (g : (Subgroup.normalizer (K : Set Γ))) : Q ⟶ Q :=
  h.desc ((ρ g.1).toHom ≫ π) (h.translate_invariant g)

/-- **Equivariance of the projection**: `π ≫ ḡ = g ≫ π`. -/
@[reassoc]
theorem proj_normalizerMap (h : IsFiniteLevelQuotient ρ K π)
    (g : (Subgroup.normalizer (K : Set Γ))) :
    π ≫ h.normalizerMap g = (ρ g.1).toHom ≫ π :=
  h.proj_desc _ _

theorem normalizerMap_one (h : IsFiniteLevelQuotient ρ K π) :
    h.normalizerMap 1 = 𝟙 Q := by
  apply h.hom_ext
  rw [proj_normalizerMap]
  simp

theorem normalizerMap_mul (h : IsFiniteLevelQuotient ρ K π)
    (g₁ g₂ : (Subgroup.normalizer (K : Set Γ))) :
    h.normalizerMap (g₁ * g₂) = h.normalizerMap g₂ ≫ h.normalizerMap g₁ := by
  apply h.hom_ext
  rw [proj_normalizerMap, proj_normalizerMap_assoc, proj_normalizerMap]
  simp [Subgroup.coe_mul, map_mul, AutOver.toHom_mul]

/-- The induced maps lie over the base: `ḡ ≫ f̄ = f̄` for the derived structure morphism. -/
theorem normalizerMap_over (h : IsFiniteLevelQuotient ρ K π)
    (g : (Subgroup.normalizer (K : Set Γ))) :
    h.normalizerMap g ≫ h.structMor = h.structMor := by
  apply h.hom_ext
  rw [proj_normalizerMap_assoc, proj_structMor, AutOver.toHom_over]

/-- **The normalizer of the level acts on the quotient `𝓜/K`**, over the base, by descent
through the universal property alone. -/
def normalizerAction (h : IsFiniteLevelQuotient ρ K π) :
    HeckeAction ((Subgroup.normalizer (K : Set Γ))) h.structMor where
  toFun g := Aut.of <| Over.isoMk (f := Over.mk h.structMor) (g := Over.mk h.structMor)
    { hom := h.normalizerMap g
      inv := h.normalizerMap g⁻¹
      hom_inv_id := by rw [← normalizerMap_mul, inv_mul_cancel, normalizerMap_one]
      inv_hom_id := by rw [← normalizerMap_mul, mul_inv_cancel, normalizerMap_one] }
    (h.normalizerMap_over g)
  map_one' := by
    apply AutOver.toHom_injective
    exact h.normalizerMap_one
  map_mul' g₁ g₂ := by
    apply AutOver.toHom_injective
    exact h.normalizerMap_mul g₁ g₂

@[simp]
theorem normalizerAction_toHom (h : IsFiniteLevelQuotient ρ K π)
    (g : (Subgroup.normalizer (K : Set Γ))) :
    (h.normalizerAction g).toHom = h.normalizerMap g := rfl

/-- `π` intertwines the all-level action and the finite-level normalizer action. -/
@[reassoc]
theorem proj_normalizerAction (h : IsFiniteLevelQuotient ρ K π)
    (g : (Subgroup.normalizer (K : Set Γ))) :
    π ≫ (h.normalizerAction g).toHom = (ρ g.1).toHom ≫ π :=
  h.proj_normalizerMap g

end IsFiniteLevelQuotient

end FiniteLevel

namespace ICMGeometry

variable {O : Type u} [CommRing O]

/-- **The all-level object over a finite model, with its genuine prime-to-`p` action**
([Va3, 3.2.3 1)–3)]).

* `carrier`, `proj`: Vasiu's `𝓜` and the projection `𝓜 ⟶ M` to the finite level.
* `healthy`, `extensionProperty`: `𝓜` is a healthy regular test scheme with the extension
  property (for real data: regular formally smooth, [Va3, 6.2.3]).
* `genericAction`: the natural `Γ`-action on the generic fibre of `𝓜` (the Shimura tower).
* `level`, `isQuotient`: `M` is the quotient of `𝓜` by the level `K`, for the integral
  action (which is derived, `action`, not supplied).

Nothing here asserts an extension property or a `Γ`-action at the finite level. -/
structure AllLevelHeckeSource (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) (Γ : Type v) [Group Γ] where
  /-- The all-level object `𝓜`. -/
  carrier : Scheme.{u}
  /-- The projection to the finite level. -/
  proj : carrier ⟶ M
  /-- `𝓜` is a healthy regular test scheme. -/
  healthy : T.IsHealthyRegular (proj ≫ f)
  /-- `𝓜` has the extension property ([Va3, 3.2.3 3)]). -/
  extensionProperty : HasExtensionProperty T (proj ≫ f)
  /-- The natural generic action of the prime-to-`p` group. -/
  genericAction : FiniteLevel.HeckeAction Γ (genericFibreStruct (proj ≫ f))
  /-- The level of the finite model. -/
  level : Subgroup Γ
  /-- `M = 𝓜/K` for the integral action extended from the generic one. -/
  isQuotient : FiniteLevel.IsFiniteLevelQuotient
    (extendGenericActionOfHealthyRegular T (proj ≫ f) healthy extensionProperty genericAction)
    level proj

namespace AllLevelHeckeSource

variable {T : HealthyRegularTestClass O} {M : Scheme.{u}} {f : M ⟶ baseScheme O}
  {Γ : Type v} [Group Γ] (A : AllLevelHeckeSource T f Γ)

/-- **The integral `Γ`-action on `𝓜`**, derived from the generic action by the all-level
extension property. -/
def action : FiniteLevel.HeckeAction Γ (A.proj ≫ f) :=
  extendGenericActionOfHealthyRegular T (A.proj ≫ f) A.healthy A.extensionProperty
    A.genericAction

/-- The integral action restricts to the generic one. -/
theorem action_generic (g : Γ) :
    genericFibreMap (A.action g).toHom (FiniteLevel.AutOver.toHom_over (A.action g)) =
      (A.genericAction g).toHom :=
  extendGenericActionOfHealthyRegular_generic T (A.proj ≫ f) A.healthy A.extensionProperty
    A.genericAction g

/-- The derived structure morphism of the quotient is the given one. -/
theorem structMor_eq : A.isQuotient.structMor = f := by
  apply A.isQuotient.hom_ext
  rw [FiniteLevel.IsFiniteLevelQuotient.proj_structMor]

/-- **The normalizer of the level acts integrally on the finite model**, over `Spec O`,
by descent from `𝓜`.  No finite-level extension property is used. -/
def finiteAction : FiniteLevel.HeckeAction (Subgroup.normalizer (A.level : Set Γ)) f where
  toFun g := Aut.of <| Over.isoMk (f := Over.mk f) (g := Over.mk f)
    { hom := A.isQuotient.normalizerMap g
      inv := A.isQuotient.normalizerMap g⁻¹
      hom_inv_id := by
        rw [← FiniteLevel.IsFiniteLevelQuotient.normalizerMap_mul, inv_mul_cancel,
          FiniteLevel.IsFiniteLevelQuotient.normalizerMap_one]
      inv_hom_id := by
        rw [← FiniteLevel.IsFiniteLevelQuotient.normalizerMap_mul, mul_inv_cancel,
          FiniteLevel.IsFiniteLevelQuotient.normalizerMap_one] }
    (by
      change A.isQuotient.normalizerMap g ≫ f = f
      apply A.isQuotient.hom_ext
      rw [FiniteLevel.IsFiniteLevelQuotient.proj_normalizerMap_assoc, ← Category.assoc, Category.assoc]
      exact FiniteLevel.AutOver.toHom_over _)
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    exact A.isQuotient.normalizerMap_one
  map_mul' g₁ g₂ := by
    apply FiniteLevel.AutOver.toHom_injective
    exact A.isQuotient.normalizerMap_mul g₁ g₂

@[simp]
theorem finiteAction_toHom (g : Subgroup.normalizer (A.level : Set Γ)) :
    (A.finiteAction g).toHom = A.isQuotient.normalizerMap g := rfl

/-- **Equivariance of `𝓜 ⟶ M`** for the all-level action and the finite normalizer action. -/
@[reassoc]
theorem proj_finiteAction (g : Subgroup.normalizer (A.level : Set Γ)) :
    A.proj ≫ (A.finiteAction g).toHom = (A.action g.1).toHom ≫ A.proj :=
  A.isQuotient.proj_normalizerMap g

end AllLevelHeckeSource

end ICMGeometry

end VasiuICM

#print axioms VasiuICM.ICMGeometry.AllLevelHeckeSource.finiteAction
#print axioms VasiuICM.ICMGeometry.AllLevelHeckeSource.proj_finiteAction

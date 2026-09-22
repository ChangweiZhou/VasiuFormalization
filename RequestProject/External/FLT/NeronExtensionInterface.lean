import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.ExtensionPropertyTestClassScope

/-!
# The donor's Néron extension property, in this project's vocabulary

The Anthropic FLT corpus (snapshot `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`,
`Definitions/Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier.lean`) states its
extension property as

```
def NeronUniqueExtension (f : X ⟶ Spec R) : Prop :=
  ∀ (T : Scheme) (t : T ⟶ Spec R), Smooth t →
    Function.Bijective (genericFibreRestrict R K f t)
```

i.e. as **bijectivity of the generic-fibre restriction map on `R`-morphisms**, for *smooth*
test schemes.  This project states [Va3, 3.2.3 3)] as a unique-existence statement,
`ICMGeometry.HasExtensionProperty`, for *healthy regular* test schemes.

This module proves the two shapes are the same statement, so that the donor's formulation
is consumable here without re-proving anything, and records precisely which of the two
differences is substantive:

* the **shape** difference (`∃!` versus `Function.Bijective`) is not a difference at all:
  `hasExtensionProperty_iff_bijective`;
* the **test class** difference is substantive and one-directional.  A healthy regular
  extension property implies the smooth one
  (`ICMGeometry.hasExtensionProperty_smoothTestClass_of_hasExtensionProperty`,
  because every `HealthyRegularTestClass` contains the smooth schemes by its Faltings
  constraint), and the converse is **not** proved and does not follow.  So a donor Néron
  bundle can be *consumed* wherever this development needs only the smooth-class extension
  property, and can **not** be used as Vasiu's extension property.
-/

noncomputable section

namespace VasiuICM
namespace NeronExtensionInterface

open AlgebraicGeometry CategoryTheory
open ICMGeometry

universe u

variable {O : Type u} [CommRing O]

/-- `O`-morphisms `Y ⟶ M` over the base, as a type. -/
abbrev HomOver {M Y : Scheme.{u}} (f : M ⟶ baseScheme O) (fY : Y ⟶ baseScheme O) : Type u :=
  {v : Y ⟶ M // v ≫ f = fY}

/-- `K`-morphisms `Y_K ⟶ M_K` over the generic base, as a type. -/
abbrev GenericHomOver {M Y : Scheme.{u}} (f : M ⟶ baseScheme O) (fY : Y ⟶ baseScheme O) :
    Type u :=
  {u : genericFibre fY ⟶ genericFibre f // u ≫ genericFibreStruct f = genericFibreStruct fY}

/-- **The generic-fibre restriction map** (donor: `genericFibreRestrict`): an `O`-morphism
`Y ⟶ M` restricts to a `K`-morphism `Y_K ⟶ M_K`. -/
def genericRestrict {M Y : Scheme.{u}} (f : M ⟶ baseScheme O) (fY : Y ⟶ baseScheme O) :
    HomOver f fY → GenericHomOver f fY :=
  fun v => ⟨genericFibreMap v.1 v.2, genericFibreMap_struct v.1 v.2⟩

/-- **The extension property is exactly bijectivity of generic-fibre restriction.**

This is the donor's `NeronUniqueExtension` shape, with the donor's `Smooth t` replaced by
membership in the test class `T`. -/
theorem hasExtensionProperty_iff_bijective (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) :
    HasExtensionProperty T f ↔
      ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
        Function.Bijective (genericRestrict f fY) := by
  constructor
  · intro h Y fY hY
    constructor
    · intro v₁ v₂ hv
      obtain ⟨w, -, hw⟩ := h fY hY _ (genericRestrict f fY v₁).2
      exact ((hw v₁ rfl).trans (hw v₂ (congrArg Subtype.val hv).symm).symm)
    · rintro ⟨u, hu⟩
      obtain ⟨v, hv, -⟩ := h fY hY u hu
      exact ⟨v, Subtype.ext hv⟩
  · intro h Y fY hY u hu
    obtain ⟨w, hw⟩ := (h fY hY).2 ⟨u, hu⟩
    refine ⟨w, congrArg Subtype.val hw, ?_⟩
    intro z hz
    exact (h fY hY).1 (Subtype.ext (hz.trans (congrArg Subtype.val hw).symm))

/-- **The donor's Néron shape gives this project's extension property for the smooth test
class.**  No healthy regular scheme occurs in the hypothesis. -/
theorem hasExtensionProperty_smoothTestClass_of_bijective {M : Scheme.{u}}
    (f : M ⟶ baseScheme O)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), Smooth fY →
      Function.Bijective (genericRestrict f fY)) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O) f :=
  (hasExtensionProperty_iff_bijective _ f).mpr h

/-- **The converse direction that is legitimate**: Vasiu's extension property yields the
donor's shape.  The opposite implication — donor shape to Vasiu's healthy regular extension
property — is *not* available, and no statement in this module provides it. -/
theorem bijective_of_hasExtensionProperty (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) (h : HasExtensionProperty T f)
    {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) (hY : Smooth fY) :
    Function.Bijective (genericRestrict f fY) :=
  (hasExtensionProperty_iff_bijective _ f).mp
    (ICMGeometry.hasExtensionProperty_smoothTestClass_of_hasExtensionProperty
      T h) fY hY

end NeronExtensionInterface
end VasiuICM

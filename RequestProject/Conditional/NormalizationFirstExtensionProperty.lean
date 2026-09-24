import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.SchemeNormalization
import RequestProject.Conditional.FiniteLevelIntegralModels
import RequestProject.Conditional.HealthyRegularGenericActionExtension

/-!
# The extension property of a relative normalization, without finite levels

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.4.1 and 6.1.2, and `GST_src/ST.tex`, §8.2.3: the
  integral canonical model of a Hodge-type Shimura variety is obtained as the
  **relative normalization** of an ambient (Siegel/Mumford) integral model in
  the Hodge-type generic Shimura object.  Its extension property
  ([Va3, 3.2.3 3)]) is proved *for the full object*: a morphism from a healthy
  regular test scheme into the ambient model is produced by the extension
  property of the ambient moduli model, and it lifts uniquely through the
  normalization because the test scheme is normal.

This module records that logical direction as an actual theorem.  It is the
**opposite** of the inverse-limit-first direction currently used by
`FullPrimeToPICM.model_extensionProperty`, which derives the extension property
of the full object from a projective-limit clause plus a *level-wise* extension
clause for all compact open levels.

## Contents

* `NormalizationLiftsHealthyRegular` — the one classical clause of the
  normalization-first route: a morphism from a healthy regular test scheme into
  the ambient model, together with a lift of its generic fibre into the generic
  fibre of the normalization, lifts uniquely through the normalization morphism
  `ν`.  This is Stacks 035Q / [Va3, 3.4.1] in exactly the shape the extension
  property consumes; it mentions no finite level and no compact open subgroup.
  Proved for generically normal test classes (the smooth class included) in
  `NormalizationLifting.normalizationLiftsHealthyRegular`.
* `hasExtensionProperty_normalization` — **the normalization-first extension
  property**: if the ambient model has the extension property and the
  normalization absorbs healthy regular test schemes, then the relative
  normalization has the extension property.  No `FiniteLevelSystem`, no
  projective limit and no level-wise extension clause occurs in the statement or
  in the proof.
* `exists_levelwise_extension_of_hasExtensionProperty` — the converse direction
  of the dependency: the **existence** half of the level-wise extension clause
  of `FullPrimeToPICM.levelwiseExtension` is a *theorem* of the extension
  property of the full object, for an arbitrary finite-level system.  So that
  clause is not an independent source input once the full object is built
  first; only its uniqueness half is extra data.
-/

noncomputable section

namespace VasiuICM
namespace NormalizationFirstEP

open AlgebraicGeometry CategoryTheory
open ICMGeometry
open VasiuICM.SchemeNormalization

universe u

variable {O : Type u} [CommRing O]

/-- **The classical lifting clause of the normalization-first route**
([Va3, 3.4.1]; Stacks 035Q).

Let `𝓝 ⟶ 𝓜` be the relative normalization of the ambient model `𝓜` in the
generic object `𝒢`.  For a healthy regular test scheme `Y ⟶ Spec O`, an
`O`-morphism `v : Y ⟶ 𝓜` and a `K`-morphism `u : Y_K ⟶ 𝓝_K` lifting the generic
fibre of `v`, there is a unique `O`-morphism `Y ⟶ 𝓝` over `𝓜` whose generic
fibre is `u`.  Mathematically this is the statement that a normal test scheme
mapping to `𝓜` and generically to `𝒢` factors through the normalization.

Nothing here refers to a finite level, a compact open subgroup or a projective
limit: the clause is about the full object only. -/
def NormalizationLiftsHealthyRegular (T : HealthyRegularTestClass O)
    (D : SchemeNormalizationData (baseScheme O)) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    ∀ (v : Y ⟶ D.model) (hv : v ≫ D.modelToBase = fY)
      (u : genericFibre fY ⟶ genericFibre D.structureMorphism),
      u ≫ genericFibreMap D.nu rfl = genericFibreMap v hv →
      ∃! w : {w : Y ⟶ D.normalization // w ≫ D.structureMorphism = fY},
        w.1 ≫ D.nu = v ∧ genericFibreMap w.1 w.2 = u

/-- **The extension property of the relative normalization, proved from the
ambient model.**

[Va3, 3.2.3 3)] for the full object `𝓝`, in Vasiu's own order of construction:

* the generic morphism `u : Y_K ⟶ 𝓝_K` is pushed into the ambient model and
  extended by the extension property of the **ambient** model `𝓜` (for the
  Hodge-type situation: the Siegel/Mumford moduli model, whose extension
  property is the good-reduction statement for abelian schemes over healthy
  regular bases);
* the resulting `O`-morphism `Y ⟶ 𝓜` lifts uniquely through the normalization
  because `Y` is normal.

Uniqueness is likewise reduced to uniqueness in the ambient model: two
extensions of `u` become, after composing with `ν`, two extensions of the same
ambient generic morphism, hence are equal, and then the lifting clause applies.

No compact open level, no `FiniteLevelSystem`, no projective-limit clause and no
level-wise extension hypothesis is used. -/
theorem hasExtensionProperty_normalization (T : HealthyRegularTestClass O)
    (D : SchemeNormalizationData (baseScheme O))
    (hamb : HasExtensionProperty T D.modelToBase)
    (hlift : NormalizationLiftsHealthyRegular T D) :
    HasExtensionProperty T D.structureMorphism := by
  intro Y fY hY u hu
  have hu' : (u ≫ genericFibreMap D.nu rfl) ≫ genericFibreStruct D.modelToBase =
      genericFibreStruct fY := by
    rw [Category.assoc, genericFibreMap_struct, hu]
  obtain ⟨v, hv, hvu⟩ := hamb.exists_extension fY hY _ hu'
  obtain ⟨w, hw, huniq⟩ := hlift fY hY v hv u hvu.symm
  refine ⟨⟨w.1, w.2⟩, hw.2, ?_⟩
  rintro ⟨z, hz⟩ hzu
  have hznu : (z ≫ D.nu) ≫ D.modelToBase = fY := by
    rw [Category.assoc]
    exact hz
  have hzv : z ≫ D.nu = v := by
    refine hamb.hom_ext hY hznu hv ?_
    rw [genericFibreMap_comp z hz D.nu rfl, hzu, hvu]
  have := huniq ⟨z, hz⟩ ⟨hzv, hzu⟩
  exact Subtype.ext (congrArg Subtype.val this)

/-! ## The prime-to-`p` action of the normalization is downstream as well -/

/-- **The full prime-to-`p` Hecke action of a normalization-first model is
constructed, not assumed.**

Once the relative normalization has the extension property
(`hasExtensionProperty_normalization`) and is itself a healthy regular test
scheme — in the source, because it is regular and formally smooth ([Va3, 6.2.3]
for `𝒞_p`) — every Hecke action on its generic fibre extends uniquely to the
integral model, by `ICMGeometry.extendGenericActionOfHealthyRegular`.

So in the normalization-first direction the `action` field of the current
full-object interface is a construction from the generic action, not an
independent datum, and it needs no finite-level tower. -/
def heckeActionOfNormalization {Γ : Type*} [Group Γ] (T : HealthyRegularTestClass O)
    (D : SchemeNormalizationData (baseScheme O))
    (hhr : T.IsHealthyRegular D.structureMorphism)
    (hamb : HasExtensionProperty T D.modelToBase)
    (hlift : NormalizationLiftsHealthyRegular T D)
    (rho : FiniteLevel.HeckeAction Γ (genericFibreStruct D.structureMorphism)) :
    FiniteLevel.HeckeAction Γ D.structureMorphism :=
  extendGenericActionOfHealthyRegular T D.structureMorphism hhr
    (hasExtensionProperty_normalization T D hamb hlift) rho

/-! ## The level-wise clause is downstream of the full extension property -/

open VasiuICM.FiniteLevel in
/-- **The existence half of the level-wise extension clause follows from the
extension property of the full object.**

For any finite-level system of an action on `f : 𝓜 ⟶ Spec O`, a healthy regular
test scheme `Y` and a `K`-morphism `u : Y_K ⟶ 𝓜_K`, the induced `K`-morphism
into the finite level `𝓜/H` extends to an `O`-morphism `Y ⟶ 𝓜/H`: extend `u`
itself by the extension property of `𝓜` and compose with the projection.

This is the machine-checked form of the dependency inversion recorded in this
round's report: in Vasiu's order of construction (full object first, quotients
afterwards) the existence half of `FullPrimeToPICM.levelwiseExtension` is a
consequence, not a hypothesis. -/
theorem exists_levelwise_extension_of_hasExtensionProperty
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {T : HealthyRegularTestClass O}
    {M : Scheme.{u}} {f : M ⟶ baseScheme O} {ρ : HeckeAction Γ f}
    (D : FiniteLevelSystem ρ) (hep : HasExtensionProperty T f)
    ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O) (hY : T.IsHealthyRegular fY)
    (u : genericFibre fY ⟶ genericFibre f)
    (hu : u ≫ genericFibreStruct f = genericFibreStruct fY)
    (H : CompactOpenSubgroup Γ) :
    ∃ (v : Y ⟶ (D H).Q) (hv : v ≫ (D H).structMor = fY),
      genericFibreMap v hv =
        u ≫ genericFibreMap (D H).proj (D H).proj_structMor := by
  obtain ⟨w, hw, hwu⟩ := hep.exists_extension fY hY u hu
  refine ⟨w ≫ (D H).proj, by rw [Category.assoc, (D H).proj_structMor, hw], ?_⟩
  rw [genericFibreMap_comp w hw (D H).proj (D H).proj_structMor, hwu]

end NormalizationFirstEP
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.NormalizationFirstEP.hasExtensionProperty_normalization
#print axioms VasiuICM.NormalizationFirstEP.exists_levelwise_extension_of_hasExtensionProperty

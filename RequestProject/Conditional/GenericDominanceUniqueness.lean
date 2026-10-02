import RequestProject.Foundations.SchematicDominanceUniqueness
import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.NormalizationFirstExtensionProperty
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Uniqueness in the extension property is a theorem, not an assumption

Informal source reference: `Va3_src/Va3_2003.tex`, l. 395 (definition of a healthy
regular scheme) and 3.2.3 3).

Vasiu's test schemes are by definition **regular** schemes **flat** over the discrete
valuation ring:

> "We call a regular scheme `Y` flat over a discrete valuation ring of mixed
> characteristic healthy if ..."

Both adjectives have concrete consequences that the extension property never has to
assume separately:

* regular implies reduced;
* flat over a domain implies that the generic fibre `Y_K` is **dense** in `Y`, because
  `Spec K ⟶ Spec O` is scheme-theoretically dominant and scheme-theoretic dominance is
  stable under flat base change.

Together with separatedness of the integral model these give the *uniqueness* half of
[Va3, 3.2.3 3)] for free.  So the extension property of an integral canonical model is
equivalent to a pure **existence** statement under these hypotheses. This does
not remove uniqueness assumptions for arbitrary test classes or nonseparated
targets.

## Contents

* `isSchemeTheoreticallyDominant_genericInclusion`,
  `isSchemeTheoreticallyDominant_genericFibreProj`, `isDominant_genericFibreProj` —
  the generic fibre of a flat `O`-scheme is dense, `O` an arbitrary domain.
* `hom_ext_of_genericFibreMap_eq` — two `O`-morphisms out of a reduced `O`-scheme with
  dense generic fibre that agree generically and agree after one separated morphism are
  equal.
* `hasExtensionProperty_of_exists` — **existence implies the extension property**.
* `normalizationLiftsHealthyRegular_of_extends` — the same reduction for the
  normalization lifting clause of `NormalizationFirstEP`: only its existence half is
  genuine input.
-/

noncomputable section

namespace VasiuICM
namespace GenericDominance

open AlgebraicGeometry CategoryTheory
open ICMGeometry

universe u

variable {O : Type u} [CommRing O]

/-! ## 1. The generic fibre of a flat `O`-scheme is dense -/

instance isAffine_baseScheme (O : Type u) [CommRing O] : IsAffine (baseScheme O) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))

instance isAffine_genericBase (O : Type u) [CommRing O] : IsAffine (genericBase O) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (FractionRing O))))

instance isAffineHom_genericInclusion (O : Type u) [CommRing O] :
    IsAffineHom (genericInclusion O) :=
  inferInstanceAs (IsAffineHom (Spec.map _))

instance quasiCompact_genericInclusion (O : Type u) [CommRing O] :
    QuasiCompact (genericInclusion O) := inferInstance

/-- `Spec K ⟶ Spec O` is scheme-theoretically dominant when `O` is a domain: the
localization map `O ⟶ Frac O` is injective. -/
instance isSchemeTheoreticallyDominant_genericInclusion [IsDomain O] :
    IsSchemeTheoreticallyDominant (genericInclusion O) := by
  constructor
  rw [Scheme.ker_of_isAffine]
  have hinj : Function.Injective ((genericInclusion O).appTop).hom := by
    show Function.Injective
      ((Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))).appTop).hom
    have key : (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of O)).hom ≫
          CommRingCat.ofHom (algebraMap O (FractionRing O)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (FractionRing O))).inv := by
      rw [← Category.assoc,
        ← Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap O (FractionRing O))),
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [key]
    intro a b hab
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom] at hab
    exact (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of O)).hom).1
      (IsFractionRing.injective O (FractionRing O)
        ((ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of (FractionRing O))).inv).1 hab))
  have : RingHom.ker ((genericInclusion O).appTop).hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hinj
  rw [this]
  ext U
  simp

/-- **The generic fibre of a flat `O`-scheme is schematically dense**: scheme-theoretic
dominance of `Spec K ⟶ Spec O` is stable under flat base change.

This is the formal content of Vasiu's standing hypothesis that a healthy regular scheme
is *flat* over the discrete valuation ring. -/
instance isSchemeTheoreticallyDominant_genericFibreProj [IsDomain O] {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) [Flat fY] :
    IsSchemeTheoreticallyDominant (genericFibreProj fY) :=
  IsSchemeTheoreticallyDominant.pullbackFst fY (genericInclusion O)

instance quasiCompact_genericFibreProj {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) :
    QuasiCompact (genericFibreProj fY) :=
  inferInstanceAs (QuasiCompact (Limits.pullback.fst fY (genericInclusion O)))

/-- **The generic fibre of a flat `O`-scheme is topologically dense.** -/
instance isDominant_genericFibreProj [IsDomain O] {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) [Flat fY] : IsDominant (genericFibreProj fY) :=
  inferInstance

/-! ## 2. Uniqueness of extensions -/

/-- **Two `O`-morphisms out of a reduced test scheme with dense generic fibre that have the
same generic fibre are equal**, as soon as they agree after one separated morphism `g`.

This is the uniqueness half of [Va3, 3.2.3 3)] with the hypotheses it actually needs: no
extension property, no level structure and no moduli interpretation occur. -/
theorem hom_ext_of_genericFibreMap_eq {M N Y : Scheme.{u}} {f : M ⟶ baseScheme O}
    {fY : Y ⟶ baseScheme O} [IsReduced Y] [IsDominant (genericFibreProj fY)]
    {g : M ⟶ N} [IsSeparated g] {v₁ v₂ : Y ⟶ M}
    (h₁ : v₁ ≫ f = fY) (h₂ : v₂ ≫ f = fY) (hg : v₁ ≫ g = v₂ ≫ g)
    (h : genericFibreMap v₁ h₁ = genericFibreMap v₂ h₂) : v₁ = v₂ := by
  refine ext_of_isDominant_of_isSeparated g hg (genericFibreProj fY) ?_
  rw [← genericFibreMap_proj v₁ h₁, ← genericFibreMap_proj v₂ h₂, h]

/-- The case `g = f` of `hom_ext_of_genericFibreMap_eq`: for a **separated** integral model
`f : 𝓜 ⟶ Spec O`, an `O`-morphism out of a reduced test scheme with dense generic fibre is
determined by its generic fibre. -/
theorem hom_ext_over_base {M Y : Scheme.{u}} {f : M ⟶ baseScheme O}
    {fY : Y ⟶ baseScheme O} [IsReduced Y] [IsDominant (genericFibreProj fY)]
    [IsSeparated f] {v₁ v₂ : Y ⟶ M} (h₁ : v₁ ≫ f = fY) (h₂ : v₂ ≫ f = fY)
    (h : genericFibreMap v₁ h₁ = genericFibreMap v₂ h₂) : v₁ = v₂ :=
  hom_ext_of_genericFibreMap_eq h₁ h₂ (by rw [h₁, h₂]) h

/-- A flat scheme over a domain has schematically dense generic fibre, so
maps into a separated model are determined generically without smoothness,
finite presentation, or reducedness of the source. -/
theorem hom_ext_over_base_of_flat [IsDomain O] {M Y : Scheme.{u}}
    {f : M ⟶ baseScheme O} {fY : Y ⟶ baseScheme O}
    [Flat fY] [IsSeparated f] {v₁ v₂ : Y ⟶ M}
    (h₁ : v₁ ≫ f = fY) (h₂ : v₂ ≫ f = fY)
    (h : genericFibreMap v₁ h₁ = genericFibreMap v₂ h₂) : v₁ = v₂ := by
  apply SchematicDominance.hom_ext_of_isSeparated f (by rw [h₁, h₂])
    (genericFibreProj fY)
  rw [← genericFibreMap_proj v₁ h₁, ← genericFibreMap_proj v₂ h₂, h]

/-! ## 3. The extension property reduces to existence -/

/-- **The source hypotheses on Vasiu's test class**: a healthy regular scheme over `O` is a
*regular* scheme *flat* over the discrete valuation ring (`Va3_src/Va3_2003.tex`, l. 395).

Only the two consequences actually used below are recorded: regular implies reduced, and
flatness is kept as such (it is what makes the generic fibre dense).  This is a property of
the test class, not new data. -/
structure IsFlatReducedTestClass (T : HealthyRegularTestClass O) : Prop where
  /-- A healthy regular scheme is regular, hence reduced. -/
  reduced : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY → IsReduced Y
  /-- A healthy regular scheme over `O` is flat over `O`. -/
  flat : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY → Flat fY

/-- The **existence half alone** of the extension property. -/
def HasExtensionPropertyExistence (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    ∀ u : genericFibre fY ⟶ genericFibre f,
      u ≫ genericFibreStruct f = genericFibreStruct fY →
        ∃ (v : Y ⟶ M) (hv : v ≫ f = fY), genericFibreMap v hv = u

/-- **Existence implies the extension property.**

For a separated integral model over a domain `O` and Vasiu's own test class (regular and
flat), the uniqueness clause of [Va3, 3.2.3 3)] is automatic. For these
hypotheses, assuming the `∃` is equivalent to assuming `∃!`. -/
theorem hasExtensionProperty_of_exists [IsDomain O] {T : HealthyRegularTestClass O}
    (hT : IsFlatReducedTestClass T) {M : Scheme.{u}} (f : M ⟶ baseScheme O) [IsSeparated f]
    (hex : HasExtensionPropertyExistence T f) : HasExtensionProperty T f := by
  intro Y fY hY u hu
  obtain ⟨v, hv, hvu⟩ := hex fY hY u hu
  haveI := hT.reduced fY hY
  haveI := hT.flat fY hY
  refine ⟨⟨v, hv⟩, hvu, ?_⟩
  rintro ⟨z, hz⟩ hzu
  exact Subtype.ext (hom_ext_over_base hz hv (by rw [hzu, hvu]))

/-- The converse is trivial, so for separated models over a domain the extension property
**is** the existence statement. -/
theorem hasExtensionProperty_iff_exists [IsDomain O] {T : HealthyRegularTestClass O}
    (hT : IsFlatReducedTestClass T) {M : Scheme.{u}} (f : M ⟶ baseScheme O) [IsSeparated f] :
    HasExtensionProperty T f ↔ HasExtensionPropertyExistence T f :=
  ⟨fun h _ fY hY u hu => h.exists_extension fY hY u hu,
   hasExtensionProperty_of_exists hT f⟩

/-- For the relative normalization, integrality of `nu` supplies separatedness.
Flat reduced test schemes therefore need only an existence proof for lifting.
No separatedness assumption on the ambient model is needed.  The existence half `hex` is
proved, for generically normal test classes, in
`NormalizationLifting.normalizationLiftsHealthyRegular`. -/
theorem normalizationLiftsHealthyRegular_of_extends [IsDomain O]
    {T : HealthyRegularTestClass O} (hT : IsFlatReducedTestClass T)
    (D : SchemeNormalization.SchemeNormalizationData (baseScheme O))
    (hex : ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ (v : Y ⟶ D.model) (hv : v ≫ D.modelToBase = fY)
        (u : genericFibre fY ⟶ genericFibre D.structureMorphism),
        u ≫ genericFibreMap D.nu rfl = genericFibreMap v hv →
        ∃ w : {w : Y ⟶ D.normalization // w ≫ D.structureMorphism = fY},
          w.1 ≫ D.nu = v ∧ genericFibreMap w.1 w.2 = u) :
    NormalizationFirstEP.NormalizationLiftsHealthyRegular T D := by
  intro Y fY hY v hv u hu
  obtain ⟨w, hw⟩ := hex fY hY v hv u hu
  haveI := hT.reduced fY hY
  haveI := hT.flat fY hY
  refine ⟨w, hw, ?_⟩
  intro z hz
  apply Subtype.ext
  exact hom_ext_of_genericFibreMap_eq z.2 w.2 (hz.1.trans hw.1.symm)
    (hz.2.trans hw.2.symm)

end GenericDominance
end VasiuICM

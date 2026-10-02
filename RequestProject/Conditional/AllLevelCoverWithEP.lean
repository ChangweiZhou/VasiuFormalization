import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.FiniteTransitionProEtaleCover

/-!
# Smooth finite-level models and all-level covers carrying the extension property

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.3 1), 2), 3), 6) (l. 1593) and
3.2.3.2 a) (l. 1663).

The single-object predicate `ICMGeometry.IsIntegralCanonicalModel` puts Mathlib `Smooth`
and the extension property on one object.  The source puts smoothness of finite type on
the finite quotients `𝓜/H` and the extension property on the all-level object `𝓜`.  This
module provides the two halves:

* `ICMGeometry.IsSmoothIntegralModel` — smooth, surjective, with a generic identification;
  no extension property;
* `ICMGeometry.AllLevelCoverWithEP` — an all-level object with a pro-étale cover of the
  finite model and the extension property.

The boundary-indexed forms and the corrected GST 8.2.4 statement are in
`RequestProject.Conditional.FiniteLevelOfICM`.
-/

noncomputable section

namespace VasiuICM

universe u

open AlgebraicGeometry CategoryTheory

namespace ICMGeometry

variable {O : Type u} [CommRing O]

/-! ## 1. The finite-level geometry, without the extension property -/

/-- **`f : M ⟶ Spec O` is a smooth integral model of `xK : X ⟶ Spec K` along
`e : M_K ≅ X`** — the finite-level clauses of [Va3, 3.2.3 2)] (smooth over `O`) and the
faithful-flatness and generic-identification clauses of [Va3, 3.2.3 1)], at one level.

This is `IsIntegralCanonicalModel` without `extensionProperty`: by [Va3, 3.2.3 2), 6)]
the extension property belongs to the all-level object, not to a finite quotient. -/
structure IsSmoothIntegralModel {M X : Scheme.{u}} (f : M ⟶ baseScheme O)
    (xK : X ⟶ genericBase O) (e : genericFibre f ≅ X) : Prop where
  /-- The model is smooth over `Spec O`. -/
  smooth : Smooth f
  /-- The model is surjective onto `Spec O`; with flatness this is faithful flatness. -/
  surjective : Surjective f
  /-- The generic-fibre identification is an isomorphism of `K`-schemes. -/
  genericIso_over : e.hom ≫ xK = genericFibreStruct f

/-- An integral canonical model in the old single-object sense is a smooth integral
model: forget the extension property. -/
theorem IsIntegralCanonicalModel.toIsSmoothIntegralModel {T : HealthyRegularTestClass O}
    {M X : Scheme.{u}} {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    {e : genericFibre f ≅ X} (h : IsIntegralCanonicalModel T f xK e) :
    IsSmoothIntegralModel f xK e :=
  ⟨h.smooth, h.surjective, h.genericIso_over⟩

/-- A smooth integral model with the extension property is an integral canonical model in
the old single-object sense.  (For real finite levels of non-compact Shimura varieties the
extension property fails, so this is only ever usable at the all-level object or in
degenerate cases.) -/
theorem IsSmoothIntegralModel.toIsIntegralCanonicalModel {T : HealthyRegularTestClass O}
    {M X : Scheme.{u}} {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    {e : genericFibre f ≅ X} (h : IsSmoothIntegralModel f xK e)
    (hep : HasExtensionProperty T f) : IsIntegralCanonicalModel T f xK e :=
  ⟨h.smooth, h.surjective, h.genericIso_over, hep⟩

/-- A smooth integral model is flat over the base. -/
theorem IsSmoothIntegralModel.flat {M X : Scheme.{u}} {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X} (h : IsSmoothIntegralModel f xK e) :
    Flat f := by
  haveI := h.smooth
  infer_instance

/-! ## 2. The all-level object carrying the extension property -/

/-- **An all-level object over the finite model `f : M ⟶ Spec O` carrying the extension
property.**

`carrier` plays the role of Vasiu's `𝓜`: `proj : 𝓜 ⟶ M` is a pro-étale cover
([Va3, 3.2.3 2)]: "`𝓜` is a pro-étale cover of the smooth scheme `𝓜/H₀`") and `𝓜` has the
extension property over `Spec O` ([Va3, 3.2.3 3)]).  Faithful flatness of `𝓜`
([Va3, 3.2.3 1)]) is derived below from that of `M`.

The finite model `M` itself is **not** required to have the extension property. -/
structure AllLevelCoverWithEP (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) where
  /-- The all-level object `𝓜`. -/
  carrier : Scheme.{u}
  /-- The projection `𝓜 ⟶ M` to the finite level. -/
  proj : carrier ⟶ M
  /-- The actual pro-étale limit presentation, retaining the finite transition
  morphisms of [Va3, 3.2.3 2)]. This is source geometry, not a normalization conclusion. -/
  projPresentation : ProEtale.FiniteTransitionProEtaleCoverData proj
  /-- `𝓜` has the extension property over `Spec O` ([Va3, 3.2.3 3)]). -/
  extensionProperty : HasExtensionProperty T (proj ≫ f)

/-- The proposition that some all-level object with the extension property lies over the
finite model. -/
def HasAllLevelCoverWithEP (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) : Prop :=
  Nonempty (AllLevelCoverWithEP T f)

namespace AllLevelCoverWithEP

variable {T : HealthyRegularTestClass O} {M : Scheme.{u}} {f : M ⟶ baseScheme O}

/-- Forgetting retained finite-transition geometry recovers the existing pro-étale predicate. -/
theorem proj_proEtale (C : AllLevelCoverWithEP T f) :
    ProEtale.IsVasiuProEtaleCover C.proj := C.projPresentation.proEtale

/-- The structure morphism `𝓜 ⟶ Spec O`. -/
def structureMorphism (C : AllLevelCoverWithEP T f) : C.carrier ⟶ baseScheme O :=
  C.proj ≫ f

/-- **[Va3, 3.2.3 1)]: `𝓜` is flat over `O`**, derived: the pro-étale cover is flat and
the finite model is flat. -/
theorem flat (C : AllLevelCoverWithEP T f) [Flat f] : Flat C.structureMorphism := by
  haveI : Flat C.proj := C.proj_proEtale.flat
  change Flat (C.proj ≫ f)
  infer_instance

/-- **[Va3, 3.2.3 1)]: `𝓜` is surjective onto `Spec O`**, derived: the pro-étale cover is
surjective and the finite model is surjective. -/
theorem surjective (C : AllLevelCoverWithEP T f) [Surjective f] :
    Surjective C.structureMorphism := by
  haveI : Surjective C.proj := C.proj_proEtale.surjective
  change Surjective (C.proj ≫ f)
  infer_instance

/-- The degenerate all-level object: a finite model which itself has the extension property
is its own all-level object, along the identity cover.  This is how the old single-object
predicate embeds in the new one. -/
def ofHasExtensionProperty (h : HasExtensionProperty T f) : AllLevelCoverWithEP T f where
  carrier := M
  proj := 𝟙 M
  projPresentation := ProEtale.FiniteTransitionProEtaleCoverData.id M
  extensionProperty := by rw [Category.id_comp]; exact h

end AllLevelCoverWithEP

end ICMGeometry

end VasiuICM

#print axioms VasiuICM.ICMGeometry.AllLevelCoverWithEP.proj_proEtale
#print axioms VasiuICM.ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty

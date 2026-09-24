import RequestProject.Conditional.FullPrimeToPQuasiCompact

/-!
# The source-faithful predicate for the **full** prime-to-`p` canonical model

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): "An integral model of `Sh_H(G,X)` over `O` is
  a **faithfully flat** scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous
  action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`."
* `Va3_src/Va3_2003.tex`, 3.2.3 2): "The integral model `𝓜` is said to be
  **smooth** if there is a compact open subgroup `H₀` of `G(𝔸_f^p)` such that for
  any inclusion `H₂ ⊂ H₁` of compact open subgroups of `H₀`, the natural
  morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism between **smooth schemes of
  finite type over `O`**.  In other words, `𝓜` is a pro-étale cover of the
  smooth scheme `𝓜/H₀` of finite type over `O_(v)`."
* `Va3_src/Va3_2003.tex`, 3.2.3 3): the extension property (EP).
* `Va3_src/Va3_2003.tex`, 3.2.3 6): "A **smooth integral model** of
  `Sh_H(G,X)` over `O_(v)` having the EP is called an **integral canonical
  model**."
* `Va3_src/Va3_2003.tex`, proof of Lemma 6.2.3: "it is enough to show that `𝒞` is
  the generic fibre of a **regular formally smooth** `E(G₂,X₂)_(p)`-scheme `𝒞_p`
  having the EP, and on which `ℋ` acts continuously …, and there is a compact
  open subgroup `ℋ₀` of `ℋ` such that `𝒞_p` is naturally a pro-étale cover of the
  **smooth quasi-compact** `E(G₂,X₂)_(p)`-scheme `𝒞_p/ℋ₀`."

## Why this module exists

The source attaches *different* properties to two *different* objects:

| source object | source properties |
| --- | --- |
| the full prime-to-`p` object `𝓜` (= `𝒞_p` in 6.2.3) | faithfully flat over `O`, prime-to-`p` action, generic identification, **EP**, `𝓜 = lim_{H^p} 𝓜/H^p`, pro-étale over `𝓜/H₀`, quasi-compact |
| each finite compact-open quotient `𝓜/H^p`, `H^p ⊆ H₀` | **smooth of finite type** over `O`, quasi-compact, surjective |
| the transitions `𝓜/H₂ ⟶ 𝓜/H₁` | finite étale surjective |

`ICMGeometry.IsIntegralCanonicalModel` puts Mathlib's `AlgebraicGeometry.Smooth`
— which includes local finite presentation — on the *single* morphism it talks
about.  That is exactly right for a finite level, and it is a strengthening of
the source for the full object: `𝓜` is a projective limit of finite levels and
is not of finite type over `O`.  Indeed
`FullHeckeICM.FullPrimeToPICM.not_smooth_model` refutes it whenever the
prime-to-`p` Hecke action is non-discrete.

`IsFullPrimeToPCanonicalModel` is the narrow, source-faithful predicate for the
full object.  Its five clauses are exactly the source clauses which are
statements about `𝓜` itself:

* `flat`, `surjective` — "faithfully flat scheme over `O`" [Va3, 3.2.3 1)];
* `genericIso_over` — the generic identification `𝓜_L ⥲ Sh_H(G,X)_L` is an
  isomorphism *of `L`-schemes* [Va3, 3.2.3 1)];
* `extensionProperty` — the EP [Va3, 3.2.3 3)];
* `quasiCompact` — the quasi-compactness over the arithmetic base which
  [Va3, 6.2.3] uses of the ambient object.

**No Mathlib `Smooth`, no `LocallyOfFinitePresentation`.**  Smoothness of finite
type belongs to the quotients and is recorded here by the finite-level theorems
(`FullPrimeToPICM.quotient_smooth` and friends, restated below as
`finiteLevelGeometry`).

## Contents

* `ICMGeometry.IsFullPrimeToPCanonicalModel` — the predicate;
* `ICMGeometry.IsIntegralCanonicalModel.toFullPrimeToP` — **compatibility
  bridge**: an ordinary finite-type integral canonical model which is
  quasi-compact over the base satisfies the full-object predicate, so old
  finite-type results remain usable through the new interface;
* `ICMGeometry.IsFullPrimeToPCanonicalModel.isIntegralCanonicalModel_of_smooth` —
  the converse strengthening, isolating Mathlib smoothness as the *only*
  difference;
* `FullHeckeICM.FullPrimeToPICM.isFullPrimeToPCanonicalModel` — **the bridge that
  matters**: Va3's full prime-to-`p` object satisfies the predicate as soon as
  the source's own generic identification [Va3, 3.2.3 1)] is given.  Flatness,
  surjectivity, quasi-compactness and the EP are theorems of the carrier;
* `FullHeckeICM.FullPrimeToPICM.finiteLevelGeometry`,
  `FullPrimeToPICM.level_isHealthyRegular` — Part C: the finite compact-open
  levels, and only they, carry the finite-type/smooth/finite-étale geometry.
-/

noncomputable section

namespace VasiuICM

namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u

variable {O : Type u} [CommRing O]

/-- **The source-faithful predicate for Va3's full prime-to-`p` canonical
model** ([Va3, 3.2.3 1), 3), 6)] together with the quasi-compactness used by
[Va3, 6.2.3]).

`f : 𝓜 ⟶ Spec O` is the structure morphism of the *full* object, `xK : X ⟶
Spec K` is the generic Shimura variety and `e : 𝓜_K ≅ X` the identification of
[Va3, 3.2.3 1)].

Deliberately **absent**: Mathlib's `Smooth f` and `LocallyOfFinitePresentation
f`.  [Va3, 3.2.3 2)] asserts smoothness of finite type of the quotients
`𝓜/H^p`, not of their projective limit; cf.
`FullHeckeICM.FullPrimeToPICM.not_smooth_model`. -/
structure IsFullPrimeToPCanonicalModel (T : HealthyRegularTestClass O) {M X : Scheme.{u}}
    (f : M ⟶ baseScheme O) (xK : X ⟶ genericBase O) (e : genericFibre f ≅ X) : Prop where
  /-- [Va3, 3.2.3 1)]: the full model is actually flat over `Spec O`.  For a
  finite level this would follow from smoothness; for the full object it is one
  half of "faithfully flat". -/
  flat : Flat f
  /-- [Va3, 3.2.3 1)]: the full model is actually surjective onto `Spec O` — the
  other half of "faithfully flat". -/
  surjective : Surjective f
  /-- [Va3, 3.2.3 2)] / [Va3, 6.2.3]: the full model is quasi-compact over its
  arithmetic base.  For Va3's full object this is a *theorem*
  (`FullHeckeICM.FullPrimeToPICM.quasiCompact_model`), obtained from the
  finite-type quotients and the finite (hence affine) transitions. -/
  quasiCompact : QuasiCompact f
  /-- [Va3, 3.2.3 1)]: the generic identification is an isomorphism of
  `K`-schemes. -/
  genericIso_over : e.hom ≫ xK = genericFibreStruct f
  /-- [Va3, 3.2.3 3)]: the full model has the extension property.  For Va3's
  full object this is a *theorem*
  (`FullHeckeICM.FullPrimeToPICM.model_extensionProperty`), by pro-étale descent
  from the level-wise extension clause. -/
  extensionProperty : HasExtensionProperty T f

namespace IsFullPrimeToPCanonicalModel

variable {T : HealthyRegularTestClass O} {M X : Scheme.{u}} {f : M ⟶ baseScheme O}
  {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X}

/-- The full object is faithfully flat over `Spec O` ([Va3, 3.2.3 1)]). -/
theorem faithfullyFlat (h : IsFullPrimeToPCanonicalModel T f xK e) :
    Flat f ∧ Surjective f :=
  ⟨h.flat, h.surjective⟩

/-- **The exact gap between the source-faithful full-object predicate and the
finite-type predicate `IsIntegralCanonicalModel`**: Mathlib smoothness, and
nothing else.  This is the strengthening that [Va3, 3.2.3 2)] does *not* make
about the full object. -/
theorem isIntegralCanonicalModel_of_smooth (h : IsFullPrimeToPCanonicalModel T f xK e)
    (hsm : Smooth f) : IsIntegralCanonicalModel T f xK e where
  smooth := hsm
  surjective := h.surjective
  genericIso_over := h.genericIso_over
  extensionProperty := h.extensionProperty

end IsFullPrimeToPCanonicalModel

/-- **Compatibility bridge for the old finite-type interface.**

An ordinary integral canonical model in the sense of
`ICMGeometry.IsIntegralCanonicalModel` — the right notion for a finite level or
for any finite-type model — satisfies the full-object predicate as soon as it is
quasi-compact over the base (automatic for a finite-type model).  So results
proved about finite-type integral canonical models remain available through the
new interface, which is what Part G of the repair asks for. -/
theorem IsIntegralCanonicalModel.toFullPrimeToP {T : HealthyRegularTestClass O}
    {M X : Scheme.{u}} {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    {e : genericFibre f ≅ X} (h : IsIntegralCanonicalModel T f xK e)
    (hqc : QuasiCompact f) : IsFullPrimeToPCanonicalModel T f xK e where
  flat := h.flat
  surjective := h.surjective
  quasiCompact := hqc
  genericIso_over := h.genericIso_over
  extensionProperty := h.extensionProperty

end ICMGeometry

namespace FullHeckeICM

open CategoryTheory AlgebraicGeometry
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

namespace FullPrimeToPICM

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}

/-- **Va3's full prime-to-`p` object is a full prime-to-`p` canonical model**
([Va3, 3.2.3 1), 2), 3), 6)]).

The *only* input is the source's own generic identification `e : 𝓜_K ≅ X` of
[Va3, 3.2.3 1)] over `Spec K`.  Everything else is a theorem of the carrier:

* flatness and surjectivity are its clauses `model_flat`, `model_surjective`;
* quasi-compactness is `quasiCompact_model`, proved from the inverse system of
  finite levels;
* the extension property is `model_extensionProperty`, proved by pro-étale
  descent from the level-wise extension clause.

In particular **no Mathlib smoothness and no local finite presentation of the
full object is required**, which is the point of the separation: those are
refuted for a non-discrete prime-to-`p` action by `not_smooth_model`. -/
theorem isFullPrimeToPCanonicalModel (X : FullPrimeToPICM Γ O T) {V : Scheme.{0}}
    (xK : V ⟶ genericBase O) (e : genericFibre X.modelStructure ≅ V)
    (he : e.hom ≫ xK = genericFibreStruct X.modelStructure) :
    IsFullPrimeToPCanonicalModel T X.modelStructure xK e where
  flat := X.model_flat
  surjective := X.model_surjective
  quasiCompact := X.quasiCompact_model
  genericIso_over := he
  extensionProperty := X.model_extensionProperty

/-- The tautological case of `isFullPrimeToPCanonicalModel`: the full object is a
full prime-to-`p` canonical model of its own generic fibre, with *no* hypothesis
whatsoever. -/
theorem isFullPrimeToPCanonicalModel_self (X : FullPrimeToPICM Γ O T) :
    IsFullPrimeToPCanonicalModel T X.modelStructure
      (genericFibreStruct X.modelStructure) (Iso.refl (genericFibre X.modelStructure)) :=
  X.isFullPrimeToPCanonicalModel _ _ (Category.id_comp _)

/-! ## Part C: the finite-level geometry, and only the finite levels -/

omit [IsTopologicalGroup Γ] in
/-- **[Va3, 3.2.3 2)] as a single statement about a finite compact-open level.**

Below the base level `H₀` a quotient `𝓜/H^p` carries the source's finite-type
geometry: it is smooth, locally of finite type, quasi-compact and surjective over
`Spec O`.  These are *derived* from the carrier's clause `isSmoothTower` and from
surjectivity of the full model; none of them is asserted of `𝓜` itself.

Note what is **not** here: the extension property.  A finite level does not
inherit it (`isICM_quotient_of_ep` has to assume it, and for the modular tower
`StandardModularLevelThreeNoExtensionProperty` refutes it at the level-three
level). -/
theorem finiteLevelGeometry (X : FullPrimeToPICM Γ O T) {H : CompactOpenSubgroup Γ}
    (h : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    Smooth (X.levels H).structMor ∧ LocallyOfFiniteType (X.levels H).structMor ∧
      QuasiCompact (X.levels H).structMor ∧ Surjective (X.levels H).structMor :=
  ⟨X.quotient_smooth h, X.isSmoothTower.locallyOfFiniteType h,
    X.isSmoothTower.quasiCompact h, X.quotient_surjective H⟩

omit [IsTopologicalGroup Γ] in
/-- **A finite compact-open level is a legitimate healthy regular test scheme**
([Va3, 3.2.2 1)], [Pur, Prop. 4.1]: Faltings' theorem, smooth implies healthy regular).

This is where the extension property may be *tested*; the source does not say
that a finite level *has* the extension property. -/
theorem level_isHealthyRegular (X : FullPrimeToPICM Γ O T) {H : CompactOpenSubgroup Γ}
    (h : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    T.IsHealthyRegular (X.levels H).structMor :=
  T.healthy_of_smooth _ (X.quotient_smooth h)

end FullPrimeToPICM

end FullHeckeICM

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.IsIntegralCanonicalModel.toFullPrimeToP
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.isFullPrimeToPCanonicalModel
#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.finiteLevelGeometry

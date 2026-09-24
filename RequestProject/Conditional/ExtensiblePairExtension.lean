import RequestProject.Conditional.AllLevelCoverWithEP

/-!
# Extensible pairs and the finite-level extension property of Va3 3.2.3.2 a)

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.1 1) (l. 1315, extensible pairs)
and 3.2.3.2 a) (l. 1663).

> 3.2.1 1) A pair `(Y,U)`, with `Y` a flat scheme over `Spec ℤ` and `U` an open subscheme of
> `Y` containing the generic fibre `Y_ℚ` of `Y` and such that the complement of `U` in `Y`
> is of codimension in `Y` at least 2, is called an extensible pair.

> 3.2.3.2 a) If `𝓜` has the EP then `𝓜/H₀` has the following extension type property: if
> `(Y,U)` is an extensible pair with `Y` a healthy regular scheme, then any morphism
> `U → 𝓜/H₀` extends uniquely to a morphism `Y → 𝓜/H₀`.

This is the extension statement the source attaches to a **finite** quotient.  It is
strictly weaker than the extension property of 3.2.3 3): over `Y = Spec O` the only
extensible pair is `(Y, Y)`, so the multiplicative-reduction witness of
`StandardModularLevelThreeNoExtensionProperty` does not contradict it.  It is the correct
replacement for the finite-level extension hypotheses flagged by audit items 2a/2b of
`docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`.

This module is groundwork for Tier D of that audit (the source-faithful extension
property).  It states; it does not prove 3.2.3.2 a), whose proof extends the pro-étale
cover across the codimension-two complement (Zariski–Nagata purity) and uses that
pro-étale covers of healthy regular schemes are healthy regular ([Va3, 3.2.2 4)]).  For the
repository's smooth test class that argument leaves the class (a pro-étale cover is not of
finite type), so `Va3ExtensiblePairDescent` is recorded for a general test class and is
**not** claimed for `smoothTestClass`.

## Contents

* `ICMGeometry.IsExtensiblePair` — [Va3, 3.2.1 1)] over the arithmetic base.
* `ICMGeometry.isExtensiblePair_top` — `(Y, Y)` is extensible for flat `Y`.
* `ICMGeometry.HasExtensiblePairExtensionProperty` — the property of [Va3, 3.2.3.2 a)].
* `ICMGeometry.Va3ExtensiblePairDescent` — [Va3, 3.2.3.2 a)] as a named source proposition.
* `ICMGeometry.AllLevelCoverWithEP.hasExtensiblePairExtensionProperty` — the finite member
  of the corrected predicate has the source's finite-level extension property, given the
  source proposition.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

universe u

variable {O : Type u} [CommRing O]

/-- **An extensible pair `(Y,U)` over the arithmetic base** — [Va3, 3.2.1 1)] with `Spec ℤ`
replaced by the arithmetic base `Spec O`: `Y` is flat over `O`, the open `U` contains the
generic fibre `Y_K`, and every point outside `U` has local ring of dimension at least two
(the complement has codimension at least two). -/
structure IsExtensiblePair {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) (U : Y.Opens) : Prop where
  /-- `Y` is flat over the base. -/
  flat : Flat fY
  /-- `U` contains the generic fibre `Y_K`. -/
  genericFibre_subset : Set.range (genericFibreProj fY).base ⊆ (U : Set Y)
  /-- The complement of `U` has codimension at least two. -/
  codim_two : ∀ y : Y, y ∉ U → (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y)

/-- `(Y, Y)` is an extensible pair for every flat `Y`. -/
theorem isExtensiblePair_top {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) [Flat fY] :
    IsExtensiblePair fY ⊤ where
  flat := inferInstance
  genericFibre_subset := fun y _ => by simp
  codim_two := fun y hy => by simp at hy

/-- **The extension property of [Va3, 3.2.3.2 a)]** for `f : M ⟶ Spec O` and a test class
`T`: for every test scheme `Y` in `T` and every extensible pair `(Y,U)`, every
`O`-morphism `U ⟶ M` extends uniquely to an `O`-morphism `Y ⟶ M`. -/
def HasExtensiblePairExtensionProperty (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    ∀ U : Y.Opens, IsExtensiblePair fY U →
      ∀ u : U.toScheme ⟶ M, u ≫ f = U.ι ≫ fY →
        ∃! v : {v : Y ⟶ M // v ≫ f = fY}, U.ι ≫ v.1 = u

/-- **[Va3, 3.2.3.2 a)] (EP case), as a named source proposition for the test class `T`.**
If the finite model `M` is smooth over `O` and covered pro-étale by an object with the
extension property, then `M` has the extensible-pair extension property.

The source proves this for Vasiu's healthy regular class.  It is not claimed here for any
particular `T`; see the module docstring for why the smooth test class needs a different
argument. -/
structure Va3ExtensiblePairDescent (T : HealthyRegularTestClass O) : Prop where
  finiteLevel : ∀ {M 𝓜 : Scheme.{u}} (f : M ⟶ baseScheme O) (π : 𝓜 ⟶ M),
    Smooth f → ProEtale.IsVasiuProEtaleCover π → HasExtensionProperty T (π ≫ f) →
      HasExtensiblePairExtensionProperty T f

/-- **The finite member of the corrected predicate has the source's finite-level extension
property**, given [Va3, 3.2.3.2 a)]: this is what replaces the (false) extension property
of a finite level. -/
theorem AllLevelCoverWithEP.hasExtensiblePairExtensionProperty
    {T : HealthyRegularTestClass O} (V : Va3ExtensiblePairDescent T) {M : Scheme.{u}}
    {f : M ⟶ baseScheme O} [Smooth f] (C : AllLevelCoverWithEP T f) :
    HasExtensiblePairExtensionProperty T f :=
  V.finiteLevel f C.proj inferInstance C.proj_proEtale C.extensionProperty

/-- On the trivial extensible pair `(Y, Y)` the extensible-pair extension property says
nothing: every morphism is its own extension. -/
theorem existsUnique_extension_top {M Y : Scheme.{u}}
    {f : M ⟶ baseScheme O} {fY : Y ⟶ baseScheme O} (u : (⊤ : Y.Opens).toScheme ⟶ M)
    (hu : u ≫ f = (⊤ : Y.Opens).ι ≫ fY) :
    ∃! v : {v : Y ⟶ M // v ≫ f = fY}, (⊤ : Y.Opens).ι ≫ v.1 = u := by
  haveI : IsIso (⊤ : Y.Opens).ι := (Scheme.topIso Y).isIso_hom
  refine ⟨⟨inv (⊤ : Y.Opens).ι ≫ u, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hu, IsIso.inv_hom_id_assoc]
  · simp
  · rintro ⟨w, hw⟩ hwu
    apply Subtype.ext
    change w = inv (⊤ : Y.Opens).ι ≫ u
    rw [← hwu, IsIso.inv_hom_id_assoc]

end VasiuICM.ICMGeometry

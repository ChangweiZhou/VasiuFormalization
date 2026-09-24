import RequestProject.Conditional.IntegralCanonicalModelGeometry

/-!
# Descent of the extension property along a split morphism

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.3.1 6) (l. 1653) and
`docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`, finding S1.

Va3 3.2.3.1 6) asserts that for a pro-étale cover `Y₁ → Y`, `Y₁` has the extension
property iff `Y` has.  The ascent half is true; the **descent half is false** in general:
`𝓜 → 𝓜/K(3)^p` is a pro-étale cover, `𝓜` has the extension property, and the finite
quotient does not (`StandardModularLevelThreeNoExtensionProperty`).  Lifting a test
morphism into `𝓜/K(3)^p` to `𝓜` needs an infinitely ramified extension, after which the
test scheme is no longer healthy regular.

Descent does hold once the cover is trivialized.  This module proves the basic trivialized
case: **the extension property descends along any morphism over the base that has a
section over the base.**  Given a test morphism `u : Y'_K → Y_K`, push it up along the
section, extend it in the cover, and push the extension back down; uniqueness is checked
after pushing up along the section again.  No pro-étaleness is needed.

This is the shape of the correct replacement for
`Va3ComponentNormalization.Va3ProEtaleExtensionPropertyDescent`, whose general form is the
false descent half.  The étale-local form (the cover trivializes on components after an
étale extension of the base ring, as in Va3 6.2.3 via 3.2.2 4) B)) additionally needs
descent of morphisms along the étale extension and is not proved here.

## Contents

* `ICMGeometry.hasExtensionProperty_of_section` — EP descends along a split morphism.
* `ICMGeometry.hasExtensionProperty_of_isIso_comp` — the isomorphism case, split by the
  inverse.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

universe u

variable {O : Type u} [CommRing O]

/-- **The extension property descends along a split morphism.**

If `q : X ⟶ Y` is a morphism over `Spec O` with a section `s : Y ⟶ X` (`s ≫ q = 𝟙 Y`)
and `X` has the extension property for a test class `T`, then so has `Y`.

This is the trivialized case of the descent half of [Va3, 3.2.3.1 6)]; the general
descent half is false (finding S1). -/
theorem hasExtensionProperty_of_section {T : HealthyRegularTestClass O} {X Y : Scheme.{u}}
    (q : X ⟶ Y) (fY : Y ⟶ baseScheme O) (s : Y ⟶ X) (hs : s ≫ q = 𝟙 Y)
    (hX : HasExtensionProperty T (q ≫ fY)) : HasExtensionProperty T fY := by
  intro Z fZ hZ u hu
  have hsO : s ≫ (q ≫ fY) = fY := by rw [← Category.assoc, hs, Category.id_comp]
  have hu' : (u ≫ genericFibreMap s hsO) ≫ genericFibreStruct (q ≫ fY) =
      genericFibreStruct fZ := by
    rw [Category.assoc, genericFibreMap_struct, hu]
  obtain ⟨⟨v, hv⟩, hvu, huniq⟩ := hX fZ hZ _ hu'
  have hvq : (v ≫ q) ≫ fY = fZ := by rw [Category.assoc, hv]
  have hsq : genericFibreMap (s ≫ q) (by rw [Category.assoc, hsO]) =
      𝟙 (genericFibre fY) :=
    (genericFibreMap_congr _ (Category.id_comp fY) hs).trans (genericFibreMap_id fY)
  refine ⟨⟨v ≫ q, hvq⟩, ?_, ?_⟩
  · change genericFibreMap (v ≫ q) hvq = u
    rw [genericFibreMap_comp v hv q rfl, hvu, Category.assoc,
      ← genericFibreMap_comp s hsO q rfl, hsq, Category.comp_id]
  · rintro ⟨w, hw⟩ hwu
    have hws : (w ≫ s) ≫ (q ≫ fY) = fZ := by rw [Category.assoc, hsO, hw]
    have hkey : (⟨w ≫ s, hws⟩ : {v : Z ⟶ X // v ≫ (q ≫ fY) = fZ}) = ⟨v, hv⟩ := by
      apply huniq
      change genericFibreMap (w ≫ s) hws = u ≫ genericFibreMap s hsO
      rw [genericFibreMap_comp w hw s hsO]
      exact congrArg (· ≫ genericFibreMap s hsO) hwu
    apply Subtype.ext
    change w = v ≫ q
    have hwv : w ≫ s = v := congrArg Subtype.val hkey
    rw [← hwv, Category.assoc, hs, Category.comp_id]

/-- The trivial instance: an isomorphism over the base is split by its inverse, so the
extension property descends along it (compare `hasExtensionProperty_of_iso`). -/
theorem hasExtensionProperty_of_isIso_comp {T : HealthyRegularTestClass O}
    {X Y : Scheme.{u}} (q : X ⟶ Y) [IsIso q] (fY : Y ⟶ baseScheme O)
    (hX : HasExtensionProperty T (q ≫ fY)) : HasExtensionProperty T fY :=
  hasExtensionProperty_of_section q fY (inv q) (IsIso.inv_hom_id q) hX

end VasiuICM.ICMGeometry

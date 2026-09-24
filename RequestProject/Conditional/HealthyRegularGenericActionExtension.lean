import RequestProject.Conditional.FullPrimeToPCanonicalModel
import RequestProject.Conditional.CorrectedPreabelianTransferSourceData

/-!
# Extending a generic Hecke action: the EP argument needs healthy regularity, not smoothness

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1), 3): an integral model carries a
  `G(𝔸_f^p)`-action whose restriction to the generic fibre is the natural one;
  the EP says that every `L`-morphism `Y_L → T_L` from a **healthy regular**
  `O`-scheme `Y` extends uniquely to `Y → T`.
* `Va3_src/Va3_2003.tex`, 3.2.2 1), 3.2.17 (Faltings; the proof of 3.2.17, Step B, is
  corrected in Vasiu's purity paper `math/0209095`, Prop. 4.1): a regular formally smooth
  scheme over a DVR of mixed characteristic whose residue characteristic exceeds
  one plus the ramification index is healthy; in particular every **smooth**
  `O`-scheme is healthy regular.
* `Va3_src/Va3_2003.tex`, proof of Lemma 6.2.3: the ambient object `𝒞_p` on which
  the compact group `ℋ` acts is a **regular formally smooth** scheme with the
  EP — *not* a smooth scheme of finite type; finite type and smoothness are
  asserted of the quotient `𝒞_p/ℋ₀`.

## Why this module exists

`ICMGeometry.extendGenericAction` in
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` extends a
generic Hecke action to the integral model.  It is stated with the hypothesis
`hsm : Smooth f`, but the hypothesis is used **exactly once**, through
`T.healthy_of_smooth f hsm`, to certify that the model itself is an admissible
*test scheme* for its own extension property.

For a finite-type model, smoothness is the natural way to certify that.  For
Va3's full prime-to-`p` object it is not available — Mathlib's `Smooth` includes
local finite presentation, which
`FullHeckeICM.FullPrimeToPICM.not_locallyOfFinitePresentation_model` refutes for
a non-discrete prime-to-`p` action — while the source's certification, "`𝒞_p` is
regular formally smooth, hence healthy regular", is exactly membership in the
test class.

So the smoothness hypothesis of the extension argument is an artifact of the
finite-type interface, and this module removes it:
`extendGenericActionOfHealthyRegular` performs the same construction from
`hhr : T.IsHealthyRegular f`.  The old statement is the special case
`extendGenericAction_eq_ofHealthyRegular` (definitional, by Faltings'
`healthy_of_smooth`), so nothing downstream is invalidated.

## Contents (no `sorry`, no new axioms)

* `ICMGeometry.extendedActionMapOfHealthyRegular` and its `_generic`, `_one`,
  `_mul` laws;
* `ICMGeometry.extendGenericActionOfHealthyRegular`,
  `ICMGeometry.extendGenericActionOfHealthyRegular_generic`;
* `ICMGeometry.extendGenericAction_eq_ofHealthyRegular` — the compatibility
  bridge with the existing smooth-model version.
-/

noncomputable section

namespace VasiuICM

namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u v

variable {O : Type u} [CommRing O]
  (T : HealthyRegularTestClass O) {M : Scheme.{u}}
  (f : M ⟶ baseScheme O) (hhr : T.IsHealthyRegular f)
  (hep : HasExtensionProperty T f)
  {Gamma : Type v} [Group Gamma]
  (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))

/-- The unique EP extension of one generic Hecke automorphism, using only that
the model is a healthy regular test scheme ([Va3, 3.2.3 3)]). -/
def extendedActionMapOfHealthyRegular (gamma : Gamma) : {a : M ⟶ M // a ≫ f = f} :=
  Classical.choose (hep f hhr (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))

/-- The EP extension has the prescribed generic restriction. -/
theorem extendedActionMapOfHealthyRegular_generic (gamma : Gamma) :
    genericFibreMap (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).1
        (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).2 =
      (rho gamma).toHom :=
  (Classical.choose_spec
    (hep f hhr (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))).1

/-- EP uniqueness promotes the generic neutral law to the integral model. -/
theorem extendedActionMapOfHealthyRegular_one :
    (extendedActionMapOfHealthyRegular T f hhr hep rho 1).1 = 𝟙 M := by
  apply hep.hom_ext hhr
    (extendedActionMapOfHealthyRegular T f hhr hep rho 1).2 (Category.id_comp f)
  rw [extendedActionMapOfHealthyRegular_generic, genericFibreMap_id]
  simp

/-- EP uniqueness promotes the generic multiplication law to the integral
model. -/
theorem extendedActionMapOfHealthyRegular_mul (sigma tau : Gamma) :
    (extendedActionMapOfHealthyRegular T f hhr hep rho (sigma * tau)).1 =
      (extendedActionMapOfHealthyRegular T f hhr hep rho tau).1 ≫
        (extendedActionMapOfHealthyRegular T f hhr hep rho sigma).1 := by
  let aSigma := extendedActionMapOfHealthyRegular T f hhr hep rho sigma
  let aTau := extendedActionMapOfHealthyRegular T f hhr hep rho tau
  have hcomp : (aTau.1 ≫ aSigma.1) ≫ f = f := by
    rw [Category.assoc, aSigma.2, aTau.2]
  apply hep.hom_ext hhr
    (extendedActionMapOfHealthyRegular T f hhr hep rho (sigma * tau)).2 hcomp
  rw [extendedActionMapOfHealthyRegular_generic,
    genericFibreMap_comp aTau.1 aTau.2 aSigma.1 aSigma.2,
    extendedActionMapOfHealthyRegular_generic, extendedActionMapOfHealthyRegular_generic]
  simp

/-- Each extended Hecke map is an automorphism over the base. -/
def extendedActionAutOfHealthyRegular (gamma : Gamma) : FiniteLevel.AutOver f := by
  let e : M ≅ M :=
    { hom := (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).1
      inv := (extendedActionMapOfHealthyRegular T f hhr hep rho gamma⁻¹).1
      hom_inv_id := by
        simpa [extendedActionMapOfHealthyRegular_one] using
          (extendedActionMapOfHealthyRegular_mul T f hhr hep rho gamma⁻¹ gamma).symm
      inv_hom_id := by
        simpa [extendedActionMapOfHealthyRegular_one] using
          (extendedActionMapOfHealthyRegular_mul T f hhr hep rho gamma gamma⁻¹).symm }
  exact Over.isoMk e (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).2

@[simp]
theorem extendedActionAutOfHealthyRegular_toHom (gamma : Gamma) :
    (extendedActionAutOfHealthyRegular T f hhr hep rho gamma).toHom =
      (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).1 := rfl

/-- **A generic Hecke action extends uniquely to a healthy regular model with
the EP** ([Va3, 3.2.3 1), 3)]).

This is the source's argument: the only property of the ambient object it uses
is that the object is itself an admissible healthy regular test scheme, which
for Va3's full prime-to-`p` object is its regular formal smoothness
([Va3, 6.2.3]'s `𝒞_p`) and for a finite level is Faltings' theorem applied to
smoothness. -/
def extendGenericActionOfHealthyRegular : FiniteLevel.HeckeAction Gamma f where
  toFun := extendedActionAutOfHealthyRegular T f hhr hep rho
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMapOfHealthyRegular_one]
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMapOfHealthyRegular_mul]

/-- The extended integral action restricts to the original generic action. -/
theorem extendGenericActionOfHealthyRegular_generic (gamma : Gamma) :
    genericFibreMap (extendGenericActionOfHealthyRegular T f hhr hep rho gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (extendGenericActionOfHealthyRegular T f hhr hep rho gamma)) =
      (rho gamma).toHom :=
  extendedActionMapOfHealthyRegular_generic T f hhr hep rho gamma

/-- **Compatibility bridge**: the existing smooth-model extension of a generic
Hecke action *is* the healthy-regular extension, applied to the healthy
regularity that Faltings' theorem derives from smoothness.  No downstream
statement changes; the smoothness hypothesis is simply seen to be inessential. -/
theorem extendGenericAction_eq_ofHealthyRegular (hsm : Smooth f) :
    extendGenericAction T f hsm hep rho =
      extendGenericActionOfHealthyRegular T f (T.healthy_of_smooth f hsm) hep rho := rfl

end ICMGeometry

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.extendGenericActionOfHealthyRegular
#print axioms VasiuICM.ICMGeometry.extendGenericActionOfHealthyRegular_generic
#print axioms VasiuICM.ICMGeometry.extendGenericAction_eq_ofHealthyRegular

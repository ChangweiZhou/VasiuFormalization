import RequestProject.Foundations.HealthyRegularActionCore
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

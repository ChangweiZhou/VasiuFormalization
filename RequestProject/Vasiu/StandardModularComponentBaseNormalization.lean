import RequestProject.Vasiu.StandardModularCyclotomicOrderIntegrallyClosed
import RequestProject.Conditional.NormalizationOfIntegrallyClosed

/-!
# The modular component base is its own normalization in its generic fibre

## The source clauses

[Va3, 6.1.2] builds the Hodge-cover integral model as *the normalization of
`𝓜_{O_(v₁)}` in the ring of fractions of `Sh_{H₁}(G₁,X₁)`* and asserts that the
resulting morphism is *a pro-étale cover of an open closed subscheme of*
`𝓜_{O_(v₁)}`; [Va3, 3.2.15] takes the same normalization for the base model.

At the fixed modular indices of this repository the arithmetic base is
`O_(v) = ℤ_(p)` with `p ≥ 5`, and the *component base* of the fixed integral
fine level-three model is the cyclotomic order
`Extension ℤ_(p) = ℤ_(p)[X]/(X²+X+1)`: its spectrum `Spec O_(v)[ζ₃]` is the
upper level of the constructed finite-level tower
`StandardModularLevelThreeComponentTower.tower`, and its generic fibre is
`Spec ℚ(ζ₃) = Spec (Extension ℚ)`.

This module evaluates the source's normalization operation there.  Combining

* `StandardModularCyclotomicOrderIntegrallyClosed.modular_mem_range_extMap_of_isIntegral`
  — the component base is integrally closed in its generic fibre, and
* `NormalizationOfIntegrallyClosed` — normalizing an already integrally closed
  affine model changes nothing,

we obtain:

* `ringNormalizationIn_eq_bot` — the integral closure of `ℤ_(p)[ζ₃]` in
  `ℚ(ζ₃)` is `ℤ_(p)[ζ₃]` itself;
* `isIso_fromNormalization` — the normalization morphism of `Spec ℤ_(p)[ζ₃]` in
  `Spec ℚ(ζ₃)` is an isomorphism;
* `isVasiuProEtaleCover_fromNormalization` — hence [Va3, 6.1.2]'s pro-étale
  clause holds for it;
* `isNormalizationOfIn_id` — the component base, with the identity morphism,
  *is* that normalization.

This settles the source's normalization clauses at the component base of the
fixed modular tower; it does not by itself settle them at the full modular
integral model, whose coordinate ring is a localization of a polynomial
extension of this component base.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace VasiuICM
namespace StandardModularComponentBaseNormalization

open AlgebraicGeometry CategoryTheory
open StandardModularIntegralComponentBase StandardModularCyclotomicOrderIntegrallyClosed
open VasiuICM.AffineNormalization VasiuICM.SchemeNormalization

variable (p : ℕ) (hp : p.Prime)

/-- The generic component base `ℚ[X]/(X²+X+1)` as an algebra over the integral
component base `ℤ_(p)[X]/(X²+X+1)`, through the base-change map `extMap`.  This
is the algebra in which [Va3, 6.1.2]'s normalization of the component base is
taken. -/
local instance algebraExtension :
    Algebra (Extension (IntLocalizedAt p hp)) (Extension ℚ) :=
  (extMap (IntLocalizedAt p hp) ℚ).toRingHom.toAlgebra

local instance isScalarTowerExtension :
    IsScalarTower (IntLocalizedAt p hp) (Extension (IntLocalizedAt p hp)) (Extension ℚ) :=
  IsScalarTower.of_algebraMap_eq fun x => ((extMap (IntLocalizedAt p hp) ℚ).commutes x).symm

/-- The structural map of the component base into its generic fibre is
injective: the integral component base is a subring of the generic one. -/
theorem algebraMap_injective :
    Function.Injective
      (algebraMap (Extension (IntLocalizedAt p hp)) (Extension ℚ)) :=
  extMap_injective (IntLocalizedAt p hp) ℚ (intLocalizedAt_algebraMap_injective p hp)

/-- **The component base is integrally closed in its generic fibre.**

The integral closure of `ℤ_(p)[ζ₃]` in `ℚ(ζ₃)` is `ℤ_(p)[ζ₃]` itself: an element
integral over the component base is integral over `ℤ_(p)` (the component base is
finite over `ℤ_(p)`), hence lies in the component base by
`StandardModularCyclotomicOrderIntegrallyClosed.modular_mem_range_extMap_of_isIntegral`. -/
theorem ringNormalizationIn_eq_bot (h : 5 ≤ p) :
    ringNormalizationIn (Extension (IntLocalizedAt p hp)) (Extension ℚ) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have hxR : IsIntegral (IntLocalizedAt p hp) x := isIntegral_trans x hx
  obtain ⟨y, hy⟩ := modular_mem_range_extMap_of_isIntegral p hp h x hxR
  exact Algebra.mem_bot.mpr ⟨y, hy⟩

/-- **[Va3, 6.1.2]'s normalization is trivial at the modular component base.**

The normalization morphism of `Spec ℤ_(p)[ζ₃]` in `Spec ℚ(ζ₃)` is an
isomorphism. -/
theorem isIso_fromNormalization (h : 5 ≤ p) :
    IsIso (specGenericMorphism (Extension (IntLocalizedAt p hp))
      (Extension ℚ)).fromNormalization :=
  NormalizationOfIntegrallyClosed.isIso_fromNormalization _ _
    (algebraMap_injective p hp) (ringNormalizationIn_eq_bot p hp h)

/-- **[Va3, 6.1.2]'s pro-étale clause at the modular component base.**

The normalization morphism of `Spec ℤ_(p)[ζ₃]` in `Spec ℚ(ζ₃)` is a Vasiu
pro-étale cover, being an isomorphism. -/
theorem isVasiuProEtaleCover_fromNormalization (h : 5 ≤ p) :
    ProEtale.IsVasiuProEtaleCover
      (specGenericMorphism (Extension (IntLocalizedAt p hp))
        (Extension ℚ)).fromNormalization :=
  NormalizationOfIntegrallyClosed.isVasiuProEtaleCover_fromNormalization _ _
    (algebraMap_injective p hp) (ringNormalizationIn_eq_bot p hp h)

/-- **The component base is the normalization of itself in its generic fibre**,
in the sense of `SchemeNormalization.IsNormalizationOfIn`, with the identity
morphism. -/
theorem isNormalizationOfIn_id (h : 5 ≤ p) :
    IsNormalizationOfIn
      (specGenericMorphism (Extension (IntLocalizedAt p hp)) (Extension ℚ))
      (𝟙 (Spec (CommRingCat.of (Extension (IntLocalizedAt p hp))))) :=
  NormalizationOfIntegrallyClosed.isNormalizationOfIn_id _ _
    (algebraMap_injective p hp) (ringNormalizationIn_eq_bot p hp h)

end StandardModularComponentBaseNormalization
end VasiuICM

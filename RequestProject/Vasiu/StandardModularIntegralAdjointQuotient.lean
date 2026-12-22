import RequestProject.Vasiu.StandardModularIntegralLevelThreeCyclotomic
import RequestProject.Vasiu.StandardModularIntegralAdjointFiniteAlgebra
import RequestProject.Vasiu.StandardModularAdjointGenericObject

/-!
# The order-two deck quotient of the level-three model over an arbitrary base

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement; the covering
  `cover → adjoint` is the degree-two quotient by the deck involution.
* `Va3_src/Va3_2003.tex`, §3.2: the arithmetic base of the integral canonical
  model.

`StandardModularAdjointGenericObject` constructs the quotient of the
**rational** fine level-three cover by the deck involution as the spectrum of
the invariant subalgebra `R^σ`.  This module repeats that construction over an
arbitrary commutative base ring `R` in which `2` is invertible — in particular
over the arithmetic base `ℤ_(p)` of the production path, where `p ≥ 5` — using
the integral deck involution of `StandardModularIntegralDeckInvolution`:

* `adjointSubalgebra R` — the invariants of the integral deck involution;
* `span_one_c_eq_top`, `moduleFinite`, `isIntegral` — the cover is a finite,
  hence integral, module over the invariants, spanned by `1` and `C`, so the
  quotient morphism is finite and integral;
* `adjoint_universal_property_ring` — the quotient universal property;
* `adjointSubalgebra_rat` — over `ℚ` the invariants are literally the already
  formalized rational adjoint ring
  `StandardModularAdjointGenericObject.adjointSubalgebra`, so the generic fibre
  of this order-two quotient is the already formalized adjoint generic
  quotient;
* `genericFibreAdjointEquiv`, `genericFibreAdjointEquiv_val` — the resulting
  identification, compatible with the existing cover-to-adjoint map.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace VasiuICM
namespace StandardModularIntegralAdjointQuotient

open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation b_isUnit c_isUnit
open StandardModularIntegralDeckInvolution


/-! ## The generic fibre is the formalized adjoint generic quotient -/

/-- Over `ℚ` the invariants of the integral deck involution are literally the
already formalized rational adjoint ring. -/
theorem adjointSubalgebra_rat :
    adjointSubalgebra ℚ = StandardModularAdjointGenericObject.adjointSubalgebra := by
  ext x
  rw [mem_adjointSubalgebra_iff,
    StandardModularAdjointGenericObject.mem_adjointSubalgebra_iff, sigmaRingHom_rat]

/-- **The generic fibre of the order-two deck quotient is the already
formalized adjoint generic quotient.** -/
def genericFibreAdjointEquiv :
    adjointSubalgebra ℚ ≃ₐ[ℚ] StandardModularAdjointGenericObject.adjointSubalgebra :=
  Subalgebra.equivOfEq _ _ adjointSubalgebra_rat

/-- The identification is compatible with the inclusions into the cover ring,
hence with the existing cover-to-adjoint map. -/
theorem genericFibreAdjointEquiv_val (x : adjointSubalgebra ℚ) :
    ((genericFibreAdjointEquiv x : StandardModularAdjointGenericObject.adjointSubalgebra) :
      StandardModularFineLevelThreeScheme.CoordinateRing) = (x : CoordinateRing ℚ) := rfl

end StandardModularIntegralAdjointQuotient
end VasiuICM

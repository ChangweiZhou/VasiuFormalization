import RequestProject.Vasiu.StandardModularLevelThreeClassifiedIntrinsicFibre

/-! # Finiteness of the actual classified prescribed-marking fibre

The constructed comparison identifies its structure map with the base change
of the existing finite original fibre. No finiteness hypothesis for the input
package or fibre is supplied.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)
variable (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)

/-- The actual input compatible fibre is finite over its coefficient base. -/
theorem classifiedInputCompatibleFibreStruct_finite
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    IsFinite (classifiedInputCompatibleFibreStruct R M b i) := by
  rw [← classifiedInputCompatibleFibreIso_over R M b hfirst hsecond i]
  infer_instance

end VasiuICM.StandardModularIntegralLevelThree
